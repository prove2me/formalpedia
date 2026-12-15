-- Prove2me | solution 1 for PosSemidefForm.cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:33:19.007299+00:00
-- url     : https://prove2.me/submissions/0d1ad8ab-e604-49bb-9eb6-4571e5a819a1

import Mathlib

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hermitian matrix the sesquilinear form is conjugate-symmetric. -/
theorem herm_form_symm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v w : ι → ℂ) :
    star w ⬝ᵥ (M *ᵥ v) = (starRingEnd ℂ) (star v ⬝ᵥ (M *ᵥ w)) := by
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Pi.star_apply, RCLike.star_def,
    Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h := hM.apply y x
  simp only [RCLike.star_def] at h
  rw [← h]
  ring

/-- Cauchy–Schwarz for the sesquilinear form of a positive semidefinite matrix. -/
theorem psd_form_cauchy_schwarz {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (v w : ι → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ w)‖ ^ 2
      ≤ (star v ⬝ᵥ (M *ᵥ v)).re * (star w ⬝ᵥ (M *ᵥ w)).re := by
  classical
  set β : ℂ := star v ⬝ᵥ (M *ᵥ w) with hβ
  set Qv : ℝ := (star v ⬝ᵥ (M *ᵥ v)).re with hQv
  set Qw : ℝ := (star w ⬝ᵥ (M *ᵥ w)).re with hQw
  have hQv0 : 0 ≤ Qv := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg v)).1
  have hQw0 : 0 ≤ Qw := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg w)).1
  have hQvC : star v ⬝ᵥ (M *ᵥ v) = (Qv : ℂ) := by
    have him := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg v)).2
    simp only [Complex.zero_im] at him
    exact Complex.ext rfl (by simpa [hQv] using him.symm)
  have hQwC : star w ⬝ᵥ (M *ᵥ w) = (Qw : ℂ) := by
    have him := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg w)).2
    simp only [Complex.zero_im] at him
    exact Complex.ext rfl (by simpa [hQw] using him.symm)
  have hsymm : star w ⬝ᵥ (M *ᵥ v) = (starRingEnd ℂ) β := herm_form_symm hM.1 v w
  have key : ∀ t : ℝ, 0 ≤ ‖β‖ ^ 2 * Qv - 2 * t * ‖β‖ ^ 2 + t ^ 2 * Qw := by
    intro t
    have h := hM.dotProduct_mulVec_nonneg (β • v + (-(t : ℂ)) • w)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, star_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, star_smul, smul_eq_mul,
      RCLike.star_def] at h
    rw [hQvC, hQwC, hsymm, ← hβ] at h
    have hmul : (starRingEnd ℂ) β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hid : β * ((starRingEnd ℂ) β * (Qv : ℂ) + (starRingEnd ℂ) (-(t : ℂ)) * (starRingEnd ℂ) β)
        + (-(t : ℂ)) * ((starRingEnd ℂ) β * β + (starRingEnd ℂ) (-(t : ℂ)) * (Qw : ℂ))
        = ((‖β‖ ^ 2 * Qv - 2 * t * ‖β‖ ^ 2 + t ^ 2 * Qw : ℝ) : ℂ) := by
      rw [show (starRingEnd ℂ) (-(t : ℂ)) = -(t : ℂ) from by simp [Complex.conj_ofReal]]
      have hre : β * ((starRingEnd ℂ) β * (Qv : ℂ) + -(t : ℂ) * (starRingEnd ℂ) β)
          + (-(t : ℂ)) * ((starRingEnd ℂ) β * β + -(t : ℂ) * (Qw : ℂ))
          = ((starRingEnd ℂ) β * β) * ((Qv : ℂ) - 2 * (t : ℂ)) + (t : ℂ) ^ 2 * (Qw : ℂ) := by
        ring
      rw [hre, hmul]
      push_cast
      ring
    rw [hid] at h
    exact_mod_cast h
  rcases eq_or_lt_of_le (sq_nonneg ‖β‖) with hzero | hpos
  · nlinarith [mul_nonneg hQv0 hQw0]
  · rcases eq_or_lt_of_le hQw0 with hQw00 | hQwpos
    · exfalso
      have h1 := key (Qv / 2 + 1)
      rw [← hQw00] at h1
      nlinarith [h1, hpos]
    · have h1 := key (‖β‖ ^ 2 / Qw)
      have h4 : 0 ≤ (‖β‖ ^ 2 * Qv - 2 * (‖β‖ ^ 2 / Qw) * ‖β‖ ^ 2
          + (‖β‖ ^ 2 / Qw) ^ 2 * Qw) * Qw := mul_nonneg h1 hQw0
      have h5 : (‖β‖ ^ 2 * Qv - 2 * (‖β‖ ^ 2 / Qw) * ‖β‖ ^ 2
          + (‖β‖ ^ 2 / Qw) ^ 2 * Qw) * Qw = ‖β‖ ^ 2 * (Qv * Qw) - (‖β‖ ^ 2) ^ 2 := by
        field_simp
        ring
      rw [h5] at h4
      by_contra hcon
      push_neg at hcon
      nlinarith [h4, hpos, mul_lt_mul_of_pos_left hcon hpos]


theorem solution {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (v w : ι → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ w)‖ ^ 2 ≤ (star v ⬝ᵥ (M *ᵥ v)).re * (star w ⬝ᵥ (M *ᵥ w)).re :=
  psd_form_cauchy_schwarz hM v w

end
