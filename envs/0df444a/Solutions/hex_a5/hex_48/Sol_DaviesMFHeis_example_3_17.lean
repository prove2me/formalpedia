-- Prove2me | solution 1 for DaviesMFHeis.example_3_17
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:30:26.146185+00:00
-- url     : https://prove2.me/submissions/ebeeee13-2041-407b-b402-9504e083016a

import Theorems.hex_47.hex_49.Thm_DaviesMFHeis_lemma_3_3
import Theorems.hex_f9.hex_61.Thm_DaviesMFHeis_observation_3_4

section

/-! # Gibbs weights on the mission's spin projectors

The exponential of the physical Hamiltonian acts by a scalar on the spin
projector. Taking its trace gives the sector's Gibbs mass, with its actual
matrix multiplicity, for all real temperatures and all spin labels.
-/

namespace DaviesPort

open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix.Norms.L2Operator

theorem spinProj_eq_cfc (n : ℕ) (s : ℝ) :
    Pi n s = cfc (Set.indicator {s * (s + 1)} (1 : ℝ → ℝ)) (S2tot n) := by
  classical
  let h := S2tot_isHermitian n
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Pi, specProj]
  congr 2
  apply congrArg diagonal
  funext i
  by_cases he : h.eigenvalues i = s * (s + 1) <;> simp [he, Function.comp_def] at *

/-- Distinct Casimir values give orthogonal physical spin projections. -/
theorem Pi_mul_Pi_of_ne {n : ℕ} {s t : ℝ}
    (hst : s * (s + 1) ≠ t * (t + 1)) : Pi n s * Pi n t = 0 := by
  rw [spinProj_eq_cfc, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _), ← cfc_zero ℝ (S2tot n)]
  apply cfc_congr
  intro x hx
  by_cases he : x = s * (s + 1) <;> simp [he, hst]


end DaviesPort

end

section

/-! # Spectral-gap transfer from the coarse generator to scalar observables -/

namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
open scoped ComplexOrder

private theorem spin_nonneg {n : ℕ} (s : spins n) : 0 ≤ (s : ℝ) := by
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp s.property
  have : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  have h : (2 : ℝ) * k ≤ n := by exact_mod_cast this
  linarith

theorem spin_proj_mul (n : ℕ) (s t : spins n) :
    Pi n s * Pi n t = if s = t then Pi n s else 0 := by
  classical
  by_cases h : s = t
  · subst t
    rw [if_pos rfl, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
      ((S2tot n).finite_real_spectrum.continuousOn _)]
    apply cfc_congr
    intro x hx
    by_cases he : x = s.val * (s.val + 1) <;> simp [he]
  · rw [if_neg h]
    apply Pi_mul_Pi_of_ne
    intro e
    have hz : (s.val-t.val) * (s.val+t.val+1) = 0 := by nlinarith
    have hp : 0 < s.val+t.val+1 := by linarith [spin_nonneg s, spin_nonneg t]
    exact h (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')))

theorem block_trace_zero {n : ℕ} (t : spins n) (h : (Pi n t).trace = 0) :
    Pi n t = 0 := by
  have hs : Pi n t * Pi n t = Pi n t := by simp [spin_proj_mul n t t]
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have hself : (Pi n t).IsHermitian := by
    rw [spinProj_eq_cfc]
    exact isSelfAdjoint_iff.mp (cfc_predicate _ _)
  simpa only [hself.eq, hs] using h


end DaviesPort.ScalarSector

end

section

/-! # Differentiating the tensor-power Pauli rotations -/

namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis

private noncomputable def pauliRotation (a : Fin 3) (t : ℝ) : Matrix Bool Bool ℂ :=
  (Real.cos t : ℂ) • 1 + ((Real.sin t : ℂ) * Complex.I) • pauli a

private theorem rotation_special (a : Fin 3) (t : ℝ) :
    pauliRotation a t ∈ Matrix.specialUnitaryGroup Bool ℂ := by
  have trig : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hd (A : Matrix Bool Bool ℂ) :
      A.det = A false false * A true true - A false true * A true false := by
    rw [← Matrix.det_submatrix_equiv_self finTwoEquiv A, Matrix.det_fin_two]
    rfl
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext x y
    fin_cases a <;> cases x <;> cases y <;>
      norm_num [pauliRotation, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
        pauli, Matrix.one_apply, Complex.conj_I, Matrix.smul_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      ring_nf <;> (try simp [Complex.I_sq, -Complex.ofReal_cos, -Complex.ofReal_sin]) <;> linear_combination trig
  · rw [hd]
    fin_cases a <;>
      norm_num [pauliRotation, pauli, Matrix.one_apply, Matrix.smul_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      ring_nf <;> (try simp [Complex.I_sq, -Complex.ofReal_cos, -Complex.ofReal_sin]) <;> linear_combination trig

private theorem rotation_entry_derivative (a : Fin 3) (x y : Bool) :
    HasDerivAt (fun t : ℝ ↦ pauliRotation a t x y) (Complex.I * pauli a x y) 0 := by
  simpa [pauliRotation, Matrix.smul_apply, Pi.add_def] using!
    (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const ((1 : Matrix Bool Bool ℂ) x y)).add
      (((Real.hasDerivAt_sin 0).ofReal_comp.mul_const Complex.I).mul_const (pauli a x y)))

private theorem tensor_rotation_derivative (n : ℕ) (a : Fin 3) (x y : Fin n → Bool) :
    HasDerivAt (fun t : ℝ ↦ tensorPow n (pauliRotation a t) x y)
      ((2 * Complex.I) * Stot n a x y) 0 := by
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun (i : Fin n) _ ↦
    rotation_entry_derivative a (x i) (y i))
  change HasDerivAt (fun t : ℝ ↦ ∏ i : Fin n, pauliRotation a t (x i) (y i)) _ 0
  apply hp.congr_deriv
  symm
  rw [Stot, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc]
  have hc : (2 * Complex.I) * (1 / 2 : ℂ) = Complex.I := by ring
  rw [hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pauliRotation, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, zero_smul, one_smul, add_zero, smul_eq_mul]
  by_cases h : ∀ j ≠ i, x j = y j
  · have hprod : (∏ j ∈ Finset.univ.erase i, (1 : Matrix Bool Bool ℂ) (x j) (y j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [Matrix.one_apply, h j (Finset.ne_of_mem_erase hj)]
    simp only [pauliAt, Matrix.of_apply, if_pos h, hprod, one_mul]
  · obtain ⟨j,hji,hne⟩ := not_forall.mp h |>.imp (fun _ hj ↦ Classical.not_imp.mp hj)
    have hprod : (∏ j ∈ Finset.univ.erase i, (1 : Matrix Bool Bool ℂ) (x j) (y j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)
      simp [Matrix.one_apply,hne]
    simp only [pauliAt, Matrix.of_apply, if_neg h, hprod, zero_mul, mul_zero]

/-- A rotation-invariant observable commutes with all three infinitesimal collective spins. -/
theorem commSU2_axes {n : ℕ} {X : Op n} (hX : X ∈ commSU2 n) (a : Fin 3) :
    Commute (Stot n a) X := by
  rw [commSU2, Submodule.mem_iInf] at hX
  have h (t : ℝ) : tensorPow n (pauliRotation a t) * X = X * tensorPow n (pauliRotation a t) :=
    sub_eq_zero.mp (hX ⟨_,rotation_special a t⟩)
  change Stot n a * X = X * Stot n a
  ext x y
  have hl := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    (tensor_rotation_derivative n a x i).mul_const (X i y))
  have hr := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    (tensor_rotation_derivative n a i y).const_mul (X x i))
  have he : (fun t : ℝ ↦ ∑ i, tensorPow n (pauliRotation a t) x i * X i y) =
      fun t ↦ ∑ i, X x i * tensorPow n (pauliRotation a t) i y :=
    funext fun t ↦ congr_fun₂ (h t) x y
  rw [he] at hl
  have e := hl.unique hr
  apply mul_left_cancel₀ (show (2 : ℂ) * Complex.I ≠ 0 by simp)
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  simpa only [mul_assoc, mul_left_comm (X x _)] using e

end DaviesPort.ScalarSector

end

section

/-! # The action of the physical generator in the scalar projector basis -/

namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis

private theorem scalar_reconstruction (n : ℕ) {X : Op n}
    (hX : X ∈ Submodule.span ℂ (Pi n '' (spins n : Set ℝ))) :
    X = ∑ t ∈ spins n, ((Pi n t * X).trace / (Pi n t).trace) • Pi n t := by
  classical
  obtain ⟨b, hb⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℂ).mp hX
  rw [← Finset.sum_coe_sort, ← hb]
  apply Finset.sum_congr rfl
  intro t _
  have hdiag : (Pi n t * (∑ s : spins n, b s • Pi n s)).trace = b t * (Pi n t).trace := by
    rw [Finset.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, spin_proj_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ h
      simp [Ne.symm h]
    · simp
  rw [hdiag]
  by_cases ht : (Pi n t).trace = 0
  · simp [block_trace_zero t ht]
  · simp [mul_div_cancel_right₀ _ ht]

theorem example_3_17 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    Asec2 n 0 0 = Asec n 0 ∧ (∀ q : ℤ, q ≠ 0 → Asec2 n 0 q = ⊥) ∧
    ∀ s ∈ spins n, Lloc β n (Pi n s) = ∑ s' ∈ spins n, Lcg β n s s' • Pi n s' := by
  have hZ (X : Op n) (h : X ∈ Asec n 0) : adL (Stot n 2) X = 0 := by
    rw [(lemma_3_3 n hn).2.2] at h
    exact sub_eq_zero.mpr (commSU2_axes h.1 2).eq
  refine ⟨le_antisymm inf_le_left ?_, ?_, ?_⟩
  · intro X hX
    refine ⟨hX,?_⟩
    change adL (Stot n 2) X - ((0 : ℤ) : ℂ) • X = 0
    simp [hZ X hX]
  · intro q hq
    apply eq_bot_iff.mpr
    rintro X ⟨h,h'⟩
    change adL (Stot n 2) X - (q : ℂ) • X = 0 at h'
    rw [hZ X h, zero_sub, neg_eq_zero, smul_eq_zero] at h'
    exact h'.resolve_left (by exact_mod_cast hq)
  · intro s hs
    apply scalar_reconstruction
    rw [(lemma_3_3 n hn).2.1]
    apply (observation_3_4 β hβ n hn).1
    rw [← (lemma_3_3 n hn).2.1]
    exact Submodule.subset_span ⟨s,hs,rfl⟩

end DaviesPort.ScalarSector

end

open Matrix MFHeisGibbs DaviesMFHeis

theorem solution (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    Asec2 n 0 0 = Asec n 0 ∧ (∀ q : ℤ, q ≠ 0 → Asec2 n 0 q = ⊥) ∧
    ∀ s ∈ spins n, Lloc β n (Pi n s) = ∑ s' ∈ spins n, Lcg β n s s' • Pi n s' := DaviesPort.ScalarSector.example_3_17 β hβ n hn
