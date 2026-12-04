-- Prove2me | solution 1 for FiniteEnergyPlane.energy_exp_smul_lt_top_of_liouville_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:24:49.167819+00:00
-- url     : https://prove2.me/submissions/e56bce69-5402-4e82-b8d8-6198162c6410

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.hex_65.hex_91.Thm_FiniteEnergyPlane_energyDensity_exp_smul_eq_of_liouville_eq
import Theorems.hex_4f.hex_83.Thm_FiniteEnergyPlane_lintegral_ball_deriv_admissible_le



/-! Sketch: finite Hofer energy of the radial lift `e^{K(|z|²-1)} w`, from the density identity
and the uniform radial bound (two published children). -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set

theorem energy_exp_smul_lt_top_of_liouville_eq_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V n) (R K : ℝ) (hR : 1 < R) (hK : 0 < K)
    (hw : ContDiffOn ℝ 1 w (ball 0 R)) (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hls : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (ds w z) = -(K * z.im))
    (hlt : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (dt w z) = K * z.re) :
    energy H (ball 0 1) (fun z => Real.exp (K * (‖z‖ ^ 2 - 1)) • w z) < ⊤ := by
  -- continuity of `ω₀` as a function of two vectors
  have hj0 : ∀ k, Continuous fun v : V n => j0 v k := by
    intro k
    unfold j0
    split_ifs <;> fun_prop
  have hom : Continuous fun p : V n × V n => omega0 p.1 p.2 := by
    unfold omega0 dot
    refine continuous_finset_sum _ fun k _ => ?_
    exact ((hj0 k).comp continuous_fst).mul ((continuous_apply k).comp continuous_snd)
  -- the `ω₀(∂ₛw, ∂ₜw)` term is bounded above on the closed unit disk
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hfd : ContinuousOn (fderiv ℝ w) (ball 0 R) :=
    hw.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hfc : ContinuousOn (fun z => omega0 (ds w z) (dt w z)) (closedBall 0 1) := by
    have h1 : ContinuousOn (fun z => (ds w z, dt w z)) (ball 0 R) := by
      unfold ds dt
      exact (hfd.clm_apply continuousOn_const).prodMk (hfd.clm_apply continuousOn_const)
    exact (hom.comp_continuousOn h1).mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hfc
  set M' := max M 0
  have hbound : ∀ (φ : ℝ → ℝ), Admissible φ → ∀ z ∈ ball (0 : ℂ) 1,
      φ (K * (‖z‖ ^ 2 - 1) / 2) * omega0 (ds w z) (dt w z) ≤ M' := by
    intro φ hφ z hz
    have hfz : omega0 (ds w z) (dt w z) ≤ M := hM ⟨z, ball_subset_closedBall hz, rfl⟩
    obtain ⟨h0, h1⟩ := hφ.2.2 (K * (‖z‖ ^ 2 - 1) / 2)
    rcases le_total 0 (omega0 (ds w z) (dt w z)) with hf | hf
    · calc _ ≤ 1 * omega0 (ds w z) (dt w z) := by gcongr
        _ ≤ M' := by rw [one_mul]; exact hfz.trans (le_max_left _ _)
    · calc _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hf
        _ ≤ M' := le_max_right _ _
  have hball1 : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hR.le
  -- the uniform bound
  have key : ∀ (φ : ℝ → ℝ), Admissible φ →
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal
        (energyDensity H φ (fun z => Real.exp (K * (‖z‖ ^ 2 - 1)) • w z) z) ≤
        ENNReal.ofReal (2 * Real.pi * K) + ENNReal.ofReal M' * volume (ball (0 : ℂ) 1) := by
    intro φ hφ
    calc _ ≤ ∫⁻ z in ball (0 : ℂ) 1, (ENNReal.ofReal
            (deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2)) + ENNReal.ofReal M') := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          rw [energyDensity_exp_smul_eq_of_liouville_eq H hH w R K hS hls hlt φ z (hball1 hz)]
          refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
          exact ENNReal.ofReal_le_ofReal (hbound φ hφ z hz)
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ _ := by
          gcongr
          exact lintegral_ball_deriv_admissible_le φ hφ K hK.le
  refine lt_of_le_of_lt (iSup₂_le key) ?_
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V n) (R K : ℝ) (hR : 1 < R) (hK : 0 < K)
    (hw : ContDiffOn ℝ 1 w (ball 0 R)) (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hls : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (ds w z) = -(K * z.im))
    (hlt : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (dt w z) = K * z.re) :
    energy H (ball 0 1) (fun z => Real.exp (K * (‖z‖ ^ 2 - 1)) • w z) < ⊤ :=
  energy_exp_smul_lt_top_of_liouville_eq_aux H hH w R K hR hK hw hS hls hlt
