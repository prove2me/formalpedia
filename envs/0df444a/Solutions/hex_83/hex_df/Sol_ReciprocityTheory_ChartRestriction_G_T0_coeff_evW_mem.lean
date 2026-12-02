-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.coeff_evW_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:59:54.387936+00:00
-- url     : https://prove2.me/submissions/efc8e13d-6f5b-41ac-8097-5a82c753b20f

import Definitions.hex_57.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_CoeffEvWMem
import Definitions.hex_f5.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SumLeSqrtCardMul
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_one {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B) :
    CoeffIn (D := D) (N := N) W 0 (1 : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B) := by
  intro β
  rw [MvPolynomial.coeff_one, pow_zero]
  split_ifs
  · exact Submodule.one_le.mp le_rfl
  · exact zero_mem _

open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_mul {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B)
    {m n : ℕ} {p q : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B}
    (hp : CoeffIn W m p) (hq : CoeffIn W n q) : CoeffIn W (m + n) (p * q) := by
  intro β
  rw [MvPolynomial.coeff_mul]
  refine Submodule.sum_mem _ (fun x hx => ?_)
  rw [pow_add]
  exact Submodule.mul_mem_mul (hp _) (hq _)

open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_pow {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B)
    {m : ℕ} {p : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B} (hp : CoeffIn W m p) (k : ℕ) :
    CoeffIn W (m * k) (p ^ k) := by
  induction k with
  | zero => simpa using aux_coeffIn_one (D := D) (N := N) W
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact aux_coeffIn_mul W ih hp

open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_prod {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B)
    {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin (D + 2) × Fin (N + 1)) B)
    (m : ι → ℕ) (h : ∀ i ∈ s, CoeffIn W (m i) (p i)) : CoeffIn W (∑ i ∈ s, m i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_coeffIn_one (D := D) (N := N) W
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_coeffIn_mul W (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_add {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B)
    {m : ℕ} {p q : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B} (hp : CoeffIn W m p) (hq : CoeffIn W m q) :
    CoeffIn W m (p + q) := by
  intro β
  rw [MvPolynomial.coeff_add]
  exact add_mem (hp β) (hq β)

open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_smul {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B)
    {m : ℕ} {p : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B} (hp : CoeffIn W m p) (c : R) :
    CoeffIn W m (MvPolynomial.C (algebraMap R B c) * p) := by
  intro β
  rw [MvPolynomial.coeff_C_mul, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hp β)

open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_X {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B)
    (q : Fin (D + 2) × Fin (N + 1)) (k : ℕ) :
    CoeffIn W 0 ((MvPolynomial.X q : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B) ^ k) := by
  intro β
  rw [MvPolynomial.coeff_X_pow, pow_zero]
  split_ifs
  · exact Submodule.one_le.mp le_rfl
  · exact zero_mem _

open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_lin {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B)
    (w : Fin (N + 1) → B) (hw : ∀ j, w j ∈ W) (i : Fin (D + 2)) :
    CoeffIn W 1 (∑ j, (MvPolynomial.X (i, j) : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B) * MvPolynomial.C (w j)) := by
  intro β
  rw [MvPolynomial.coeff_sum, pow_one]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · exact hw j
  · exact zero_mem _

open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_evW {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B)
    (w : Fin (N + 1) → B) (hw : ∀ j, w j ∈ W) {n : ℕ}
    (Q : MvPolynomial (UXVar D N) R) (hx : XHom n Q) : CoeffIn W n (evW w Q) := by
  classical
  have hQ : Q = ∑ s ∈ Q.support, MvPolynomial.monomial s (Q.coeff s) := Q.as_sum
  have hsum : ∀ (S : Finset (UXVar D N →₀ ℕ))
      (f : (UXVar D N →₀ ℕ) → MvPolynomial (Fin (D + 2) × Fin (N + 1)) B),
      (∀ s ∈ S, CoeffIn W n (f s)) → CoeffIn W n (∑ s ∈ S, f s) := by
    intro S f hf β
    rw [MvPolynomial.coeff_sum]
    exact Submodule.sum_mem _ (fun s hs => hf s hs β)
  unfold evW
  rw [hQ, map_sum]
  refine hsum _ _ (fun s hs => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_apply]
  refine aux_coeffIn_smul W ?_ _
  unfold Finsupp.prod
  have hprod := aux_coeffIn_prod W s.support
    (fun i => (Sum.elim (fun p => (MvPolynomial.X p : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B))
      (fun i' => ∑ j, (MvPolynomial.X (i', j) : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B) * MvPolynomial.C (w j)) i) ^ (s i))
    (fun i => Sum.elim (fun _ => 0) (fun i' => s (Sum.inr i')) i) (by
      intro i _
      rcases i with p | i'
      · exact aux_coeffIn_X W p (s (Sum.inl p))
      · simpa using aux_coeffIn_pow W (aux_coeffIn_lin W w hw i') (s (Sum.inr i')))
  have hn : ∑ i ∈ s.support, (Sum.elim (fun _ => (0:ℕ)) (fun i' => s (Sum.inr i')) i) = n := by
    rw [← hx s hs]
    unfold xDeg
    rw [Finset.sum_subset (Finset.subset_univ _), Fintype.sum_sum_type]
    · simp
    · intro i _ hi
      rcases i with p | i'
      · simp
      · simpa using hi
  rw [hn] at hprod
  exact hprod
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open MvPolynomial
variable {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ}
variable (W : Submodule R B)
theorem _root_.solution (w : Fin (N + 1) → B) {n : ℕ} (Q : MvPolynomial (UXVar D N) R)
    (hx : XHom n Q) (β : Fin (D + 2) × Fin (N + 1) →₀ ℕ) :
    coeff β (evW w Q) ∈
      Submodule.span R (Set.range fun s : Fin n → Fin (N + 1) => ∏ k, w (s k))  := by
  have h1 := aux_evW (Submodule.span R (Set.range w)) w (fun j => Submodule.subset_span ⟨j, rfl⟩) Q hx β
  rw [Submodule.span_pow] at h1
  refine Submodule.span_mono ?_ h1
  intro x hx'
  rw [Set.mem_pow] at hx'
  obtain ⟨f, rfl⟩ := hx'
  choose j hj using fun k => (f k).2
  refine ⟨j, ?_⟩
  rw [List.prod_ofFn]
  simp only [hj]

