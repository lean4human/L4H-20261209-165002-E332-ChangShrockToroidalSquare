import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin

/-- The two independent Potts indeterminates. -/
abbrev ChangShrockSquare.Coeff := MvPolynomial (Fin 2) ℤ

noncomputable def ChangShrockSquare.q : ChangShrockSquare.Coeff := MvPolynomial.X 0
noncomputable def ChangShrockSquare.v : ChangShrockSquare.Coeff := MvPolynomial.X 1

/-- Cyclic adjacency on the transverse slice. -/
def ChangShrockSquare.Adjacent {L : ℕ} (i j : Fin L) : Prop :=
  (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val

/-- The degree-(L-1) slice diagrams. The symbol 0 labels an unmarked singleton.
A diagram has either all singletons or one marked double block on adjacent sites. -/
def ChangShrockSquare.Native (L : ℕ) [NeZero L] (f : Fin L → Fin L) : Prop :=
  (∃ σ : Equiv.Perm (Fin L), f = σ) ∨
  ∃ (σ : Equiv.Perm (Fin L)) (i j : Fin L),
    i ≠ j ∧ ChangShrockSquare.Adjacent i j ∧ σ i = 0 ∧
      f = Function.update (σ : Fin L → Fin L) i (σ j)

abbrev ChangShrockSquare.State (L : ℕ) [NeZero L] := {f : Fin L → Fin L // ChangShrockSquare.Native L f}
abbrev ChangShrockSquare.Space (L : ℕ) [NeZero L] := ChangShrockSquare.State L →₀ ChangShrockSquare.Coeff

/-- Diagrams outside this degree block contribute zero. -/
noncomputable def ChangShrockSquare.ket {L : ℕ} [NeZero L] (f : Fin L → Fin L) : ChangShrockSquare.Space L :=
  open Classical in
  if h : ChangShrockSquare.Native L f then Finsupp.single ⟨f, h⟩ 1 else 0

/-- Join two current components in the degree-(L-1) block. -/
noncomputable def ChangShrockSquare.join {L : ℕ} [NeZero L] (i j : Fin L) :
    Module.End ChangShrockSquare.Coeff (ChangShrockSquare.Space L) :=
  Finsupp.linearCombination ChangShrockSquare.Coeff fun s =>
    if s.val i = s.val j then Finsupp.single s 1
    else if s.val i = 0 then ChangShrockSquare.ket (Function.update s.val i (s.val j))
    else if s.val j = 0 then ChangShrockSquare.ket (Function.update s.val j (s.val i))
    else 0

/-- Detach a site. Closing an unmarked singleton gives a factor of q.
Losing a marked block contributes zero. -/
noncomputable def ChangShrockSquare.detach {L : ℕ} [NeZero L] (i : Fin L) :
    Module.End ChangShrockSquare.Coeff (ChangShrockSquare.Space L) :=
  Finsupp.linearCombination ChangShrockSquare.Coeff fun s =>
    if s.val i = 0 then ChangShrockSquare.q • Finsupp.single s 1
    else if ∃ j, j ≠ i ∧ s.val j = s.val i then ChangShrockSquare.ket (Function.update s.val i 0)
    else 0

/-- The longitudinal product in Eq. (2.34). -/
noncomputable def ChangShrockSquare.vertical (L : ℕ) [NeZero L] :
    Module.End ChangShrockSquare.Coeff (ChangShrockSquare.Space L) :=
  (List.ofFn fun i : Fin L =>
    ChangShrockSquare.v • (1 : Module.End ChangShrockSquare.Coeff (ChangShrockSquare.Space L)) +
      ChangShrockSquare.detach i).prod

/-- The square transverse product in Eq. (2.34) uses every cyclic bond,
including both parallel bonds at width two. -/
noncomputable def ChangShrockSquare.horizontal (L : ℕ) [NeZero L] :
    Module.End ChangShrockSquare.Coeff (ChangShrockSquare.Space L) :=
  (List.ofFn fun i : Fin L =>
    (1 : Module.End ChangShrockSquare.Coeff (ChangShrockSquare.Space L)) +
      ChangShrockSquare.v • ChangShrockSquare.join i (Fin.ofNat L (i.val + 1))).prod

/-- The degree-(L-1) toroidal square transfer operator from Eq. (2.35). -/
noncomputable def ChangShrockSquare.transfer (L : ℕ) [NeZero L] :
    Module.End ChangShrockSquare.Coeff (ChangShrockSquare.Space L) :=
  ChangShrockSquare.vertical L * ChangShrockSquare.horizontal L

/-- Chang–Shrock, arXiv:cond-mat/0506274v1, §V.C, Eq. (5.18) in the Potts form (5.21). -/
def wishpool_target_prop : Prop :=
  ∀ (L : ℕ) (hL : 2 ≤ L),
    letI : NeZero L := ⟨by omega⟩
    ∃ w : ChangShrockSquare.Space L, w ≠ 0 ∧
      ChangShrockSquare.transfer L w =
        (ChangShrockSquare.v ^ (L - 1) * (ChangShrockSquare.v + ChangShrockSquare.q)) • w
