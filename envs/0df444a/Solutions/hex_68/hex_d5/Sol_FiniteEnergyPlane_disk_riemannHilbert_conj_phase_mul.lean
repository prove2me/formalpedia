-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_conj_phase_mul
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T10:23:16.607105+00:00
-- url     : https://prove2.me/submissions/1624eb50-0e2e-4247-bd0d-42f8ec164138

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_81.hex_98.Thm_FiniteEnergyPlane_contDiffOn_comp_arg
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff Real

lemma rhu_dbar_mul {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ (fun y => u y * v y) z 1 + I * fderiv ℝ (fun y => u y * v y) z I =
      u z * (fderiv ℝ v z 1 + I * fderiv ℝ v z I) + v z * (fderiv ℝ u z 1 + I * fderiv ℝ u z I) := by
  have h := fderiv_mul hu hv
  change fderiv ℝ (u * v) z 1 + I * fderiv ℝ (u * v) z I = _
  rw [h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma rhu_norm_dbar_le (u : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ u z 1 + I * fderiv ℝ u z I‖ ≤ 2 * ‖fderiv ℝ u z‖ := by
  calc ‖fderiv ℝ u z 1 + I * fderiv ℝ u z I‖ ≤ ‖fderiv ℝ u z 1‖ + ‖I * fderiv ℝ u z I‖ :=
        norm_add_le _ _
    _ = ‖fderiv ℝ u z 1‖ + ‖fderiv ℝ u z I‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖fderiv ℝ u z‖ + ‖fderiv ℝ u z‖ :=
        add_le_add (by simpa using (fderiv ℝ u z).le_opNorm 1)
          (by simpa using (fderiv ℝ u z).le_opNorm I)
    _ = 2 * ‖fderiv ℝ u z‖ := by ring

/-- Multiplying a solution `w` of the disk Riemann–Hilbert problem by the conjugate of the angular
extension `Φ(z) = φ(arg z / 2π)` of the boundary loop: the product is smooth on the punctured closed
disk, real on the unit circle, and satisfies `|∂ₛg + i ∂ₜg| ≤ C |g|` on every annulus
`a ≤ |z| < 1`. -/
theorem disk_riemannHilbert_conj_phase_mul_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hper : Function.Periodic φ 1) (h0 : ∀ t, φ t ≠ 0) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = 0)
    (hbd : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t) :
    ContDiffOn ℝ ∞ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z)
        (closedBall 0 1 \ {0}) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, (starRingEnd ℂ (φ (arg z / (2 * π))) * w z).im = 0) ∧
      ∀ a > (0 : ℝ), ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, a ≤ ‖z‖ →
        ‖fderiv ℝ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z) z 1 +
            Complex.I * fderiv ℝ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z) z
              Complex.I‖ ≤
          C * ‖starRingEnd ℂ (φ (arg z / (2 * π))) * w z‖ := by
  set Φ : ℂ → ℂ := fun z => φ (arg z / (2 * π)) with hΦ
  set u : ℂ → ℂ := fun z => starRingEnd ℂ (Φ z) with hu
  have hΦs : ContDiffOn ℝ ∞ Φ {0}ᶜ := contDiffOn_comp_arg hφ hper
  have hus : ContDiffOn ℝ ∞ u {0}ᶜ :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hΦs)
  have hΦ0 : ∀ z, Φ z ≠ 0 := fun z => h0 _
  have hu0 : ∀ z, u z ≠ 0 := fun z => by simpa [hu] using hΦ0 z
  refine ⟨?_, ?_, ?_⟩
  · exact (hus.mono fun z hz => hz.2).mul (hw.mono diff_subset)
  · intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hzt : ccwLoop 1 (arg z / (2 * π)) = z := by
      simp only [ccwLoop]
      have : ((2 * π * (arg z / (2 * π)) : ℝ) : ℂ) = (arg z : ℂ) := by
        congr 1; field_simp
      rw [this]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz1]
    obtain ⟨r, hr⟩ := hbd (arg z / (2 * π))
    rw [hzt] at hr
    rw [hr, Complex.real_smul, ← mul_assoc, mul_comm (starRingEnd ℂ _) (r : ℂ), mul_assoc,
      Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · intro a ha
    set K : Set ℂ := closedBall 0 1 ∩ {z | a ≤ ‖z‖} with hK
    have hKc : IsCompact K :=
      (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
    have hK0 : K ⊆ {0}ᶜ := fun z hz h => by
      have := hz.2; simp only [mem_setOf_eq, mem_singleton_iff.1 h, norm_zero] at this; linarith
    obtain ⟨MA, hMA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hA.continuousOn
    obtain ⟨P, hP⟩ := hKc.exists_bound_of_continuousOn (hΦs.continuousOn.mono hK0)
    obtain ⟨Q, hQ⟩ := hKc.exists_bound_of_continuousOn
      ((hΦs.continuousOn.mono hK0).inv₀ fun z _ => hΦ0 z)
    obtain ⟨D, hD⟩ := hKc.exists_bound_of_continuousOn
      ((hus.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).mono hK0)
    refine ⟨(P * MA + 2 * D) * Q, fun z hz haz => ?_⟩
    have hzK : z ∈ K := ⟨ball_subset_closedBall hz, haz⟩
    have hz0 : z ≠ 0 := fun h => hK0 hzK h
    have hwd : DifferentiableAt ℝ w z :=
      (hw.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hz)
        ball_subset_closedBall)).differentiableAt (by norm_num)
    have hud : DifferentiableAt ℝ u z :=
      (hus.contDiffAt (isOpen_compl_singleton.mem_nhds hz0)).differentiableAt (by norm_num)
    have hdw : fderiv ℝ w z 1 + I * fderiv ℝ w z I = -(A z (w z)) := by
      have := heq z hz
      simp only [ds, dt] at this
      linear_combination this
    have key := rhu_dbar_mul hud hwd
    show ‖fderiv ℝ (fun y => u y * w y) z 1 + I * fderiv ℝ (fun y => u y * w y) z I‖ ≤
      (P * MA + 2 * D) * Q * ‖u z * w z‖
    rw [key, hdw]
    have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA 0 (mem_closedBall_self zero_le_one))
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD z hzK)
    have huz : ‖u z‖ = ‖Φ z‖ := by simp [hu]
    have hPz : ‖u z‖ ≤ P := huz ▸ hP z hzK
    have hQz : ‖(Φ z)⁻¹‖ ≤ Q := hQ z hzK
    have hwq : ‖w z‖ ≤ Q * ‖u z * w z‖ := by
      have : ‖w z‖ = ‖(Φ z)⁻¹‖ * ‖u z * w z‖ := by
        rw [norm_mul, huz, ← mul_assoc, ← norm_mul, inv_mul_cancel₀ (hΦ0 z), norm_one, one_mul]
      rw [this]; exact mul_le_mul_of_nonneg_right hQz (norm_nonneg _)
    have hAw : ‖A z (w z)‖ ≤ MA * ‖w z‖ :=
      ((A z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hMA z (ball_subset_closedBall hz)) (norm_nonneg _))
    have hdu : ‖fderiv ℝ u z 1 + I * fderiv ℝ u z I‖ ≤ 2 * D :=
      (rhu_norm_dbar_le u z).trans (by linarith [hD z hzK])
    calc ‖u z * -(A z (w z)) + w z * (fderiv ℝ u z 1 + I * fderiv ℝ u z I)‖
        ≤ ‖u z‖ * (MA * ‖w z‖) + ‖w z‖ * (2 * D) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_neg]
            exact mul_le_mul_of_nonneg_left hAw (norm_nonneg _)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hdu (norm_nonneg _)
      _ = (‖u z‖ * MA + 2 * D) * ‖w z‖ := by ring
      _ ≤ (P * MA + 2 * D) * (Q * ‖u z * w z‖) := by
          have hP0 : 0 ≤ P := (norm_nonneg _).trans hPz
          apply mul_le_mul _ hwq (norm_nonneg _) (by positivity)
          nlinarith
      _ = (P * MA + 2 * D) * Q * ‖u z * w z‖ := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Complex
open scoped ContDiff Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hper : Function.Periodic φ 1) (h0 : ∀ t, φ t ≠ 0) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = 0)
    (hbd : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t) :
    ContDiffOn ℝ ∞ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z)
        (closedBall 0 1 \ {0}) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, (starRingEnd ℂ (φ (arg z / (2 * π))) * w z).im = 0) ∧
      ∀ a > (0 : ℝ), ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, a ≤ ‖z‖ →
        ‖fderiv ℝ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z) z 1 +
            Complex.I * fderiv ℝ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z) z
              Complex.I‖ ≤
          C * ‖starRingEnd ℂ (φ (arg z / (2 * π))) * w z‖ :=
  disk_riemannHilbert_conj_phase_mul_aux A hA φ hφ hper h0 w hw heq hbd
