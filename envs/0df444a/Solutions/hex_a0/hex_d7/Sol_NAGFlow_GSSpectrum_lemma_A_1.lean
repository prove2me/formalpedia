-- Prove2me | solution 1 for NAGFlow.GSSpectrum.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:28.122754+00:00
-- url     : https://prove2.me/submissions/8c99bd6d-08b8-4e70-8585-e771cf5fdac8

import Mathlib
import Definitions.hex_ad.hex_f2.Def_NAGFlow_GSSpectrum_Setting

open Matrix NAGFlow.GSSpectrum

private lemma pencil_det_zero (L U : Matrix (Fin 2) (Fin 2) ℝ) (hL : IsUnit L.det)
    {θ : ℂ} (hθ : θ ∈ cspec (L⁻¹ * U)) :
    (θ • L.map (algebraMap ℝ ℂ) - U.map (algebraMap ℝ ℂ)).det = 0 := by
  let f := algebraMap ℝ ℂ
  have hzero : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) θ - (L⁻¹ * U).map f).det = 0 := by
    simpa [cspec, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, f] using hθ
  have hmul : L.map f * (L⁻¹ * U).map f = U.map f := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv_cancel_left L U hL]
  have h := congrArg (fun x : ℂ => (L.map f).det * x) hzero
  rw [← Matrix.det_mul, mul_sub, hmul, Algebra.algebraMap_eq_smul_one θ,
    mul_smul_comm, mul_one, mul_zero] at h
  exact h

private lemma gs_quadratic (a b c d α : ℝ)
    (hD : 0 < 1 + (a + d) * α + a * d * α ^ 2)
    {θ : ℂ} (hθ : θ ∈ cspec (ER α (Rmat a b c d))) :
    ((1 + (a + d) * α + a * d * α ^ 2 : ℝ) : ℂ) * θ ^ 2 -
      ((2 + (a + d) * α - b * c * α ^ 2 : ℝ) : ℂ) * θ + 1 = 0 := by
  let M := lowerTri2 (Rmat a b c d)
  let L := 1 - α • M
  let U := 1 + α • (Rmat a b c d - M)
  have hL : L.det = 1 + (a + d) * α + a * d * α ^ 2 := by
    simp [L, M, lowerTri2, Rmat, Matrix.det_fin_two]
    ring
  have hp := pencil_det_zero L U (isUnit_iff_ne_zero.mpr (hL.symm ▸ hD.ne')) hθ
  simp [L, U, M, lowerTri2, Rmat, Matrix.det_fin_two] at hp
  push_cast
  linear_combination hp

private lemma quadratic_modulus {D T : ℝ} (hD : 0 < D) (hdisc : T ^ 2 ≤ 4 * D)
    {θ : ℂ} (heq : (D : ℂ) * θ ^ 2 - (T : ℂ) * θ + 1 = 0) :
    ‖θ‖ = 1 / Real.sqrt D := by
  have hreal := congrArg Complex.re heq
  have himag := congrArg Complex.im heq
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hreal himag
  have hprod : (2 * D * θ.re - T) * θ.im = 0 := by
    linear_combination himag
  have hx : 2 * D * θ.re - T = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · rw [h] at hreal
      apply (sq_nonpos_iff _).mp
      linear_combination 4 * D * hreal + hdisc
  have hnorm : Complex.normSq θ = 1 / D := by
    rw [Complex.normSq_apply, eq_div_iff hD.ne']
    linear_combination θ.re * hx - hreal
  rw [Complex.norm_def, hnorm, Real.sqrt_div zero_le_one, Real.sqrt_one]

theorem solution (a b c d α : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (htr : (Rmat a b c d).trace < 0) (hdet : 0 < (Rmat a b c d).det) (hα : 0 < α)
    (h126l : |(Rmat a b c d).trace| - 2 * Real.sqrt (Rmat a b c d).det ≤ b * c * α)
    (h126u : b * c * α ≤ |(Rmat a b c d).trace| + 2 * Real.sqrt (Rmat a b c d).det) :
    IsSpecRadius (ER α (Rmat a b c d))
        (1 / Real.sqrt (1 + |(Rmat a b c d).trace| * α + a * d * α ^ 2)) ∧
      (∀ θ ∈ cspec (ER α (Rmat a b c d)),
        ‖θ‖ = 1 / Real.sqrt (1 + |(Rmat a b c d).trace| * α + a * d * α ^ 2)) ∧
      1 / Real.sqrt (1 + |(Rmat a b c d).trace| * α + a * d * α ^ 2) < 1 := by
  have htrace : |(Rmat a b c d).trace| = a + d := by
    rw [abs_of_neg htr, Rmat, Matrix.trace_fin_two_of]
    ring
  have hδ : (Rmat a b c d).det = a * d + b * c := by
    simp [Rmat, Matrix.det_fin_two]
    ring
  simp only [htrace, hδ] at hdet h126l h126u ⊢
  have hs : 0 < a + d := htrace ▸ abs_pos.mpr htr.ne
  let D := 1 + (a + d) * α + a * d * α ^ 2
  let T := 2 + (a + d) * α - b * c * α ^ 2
  have hD1 : 1 < D := by
    dsimp [D]
    exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ (mul_pos hs hα)) (by positivity)
  have hD : 0 < D := lt_trans zero_lt_one hD1
  have hdisc : T ^ 2 ≤ 4 * D := by
    have hw : (a + d - b * c * α) ^ 2 ≤ (2 * Real.sqrt (a * d + b * c)) ^ 2 :=
      sq_le_sq' (by linarith only [h126u]) (by linarith only [h126l])
    rw [mul_pow, Real.sq_sqrt (add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc))] at hw
    dsimp [T, D]
    linear_combination α ^ 2 * hw
  have hall : ∀ θ ∈ cspec (ER α (Rmat a b c d)), ‖θ‖ = 1 / Real.sqrt D :=
    fun _ hθ => quadratic_modulus hD hdisc (gs_quadratic a b c d α hD hθ)
  refine ⟨?_, hall, ?_⟩
  · have hne : (cspec (ER α (Rmat a b c d))).Nonempty :=
      spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _
    obtain ⟨θ, hθ⟩ := hne
    refine ⟨⟨θ, hθ, hall θ hθ⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hall z hz).le
  · have hsqrt := Real.sqrt_lt_sqrt zero_le_one hD1
    rw [Real.sqrt_one] at hsqrt
    exact (div_lt_one (Real.sqrt_pos.mpr hD)).mpr hsqrt
