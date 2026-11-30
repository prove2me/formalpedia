-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_local_bound_d2543aa870a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:33:56.216539+00:00
-- url     : https://prove2.me/submissions/a6d3b162-db5e-4cdc-8ca4-1faff79eada0

import Mathlib
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsBergmanComplete
import Definitions.hex_cc.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
import Definitions.hex_8c.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PBergmanComplete
import Theorems.hex_d3.hex_61.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_subMean_5ca87175ab0c
import Theorems.hex_43.hex_88.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_isOpen_iff_3d007405dc62


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
theorem _root_.solution (hD : TopDensityChart.Statement) (A : FinHolAtlas D U)
    (L₂ L : HolLineBundle A) (m : ℕ) (ψ : Fin A.n → U → ℝ)
    (hψc : ∀ k, ContinuousOn (ψ k ∘ (A.chart k).symm) (A.chart k).target)
    (hψ : ∀ k l, ∀ x ∈ (A.chart k).source ∩ (A.chart l).source,
      ψ k x = ψ l x + Real.log (‖L₂.g k l x * L.g k l x ^ m‖ ^ 2))
    (c : Fin A.n) (y₀ : Fin D → ℂ) (hy₀ : y₀ ∈ (A.chart c).target) :
    ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ H ∈ topSections A L₂ L m, ∀ z ∈ Metric.closedBall y₀ R,
      ENNReal.ofReal (‖H c ((A.chart c).symm z)‖ ^ 2) ≤ C * topNormSq A ψ H := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (A.chart c).open_target y₀ hy₀
  set R := r / 3 with hRdef
  have hR : 0 < R := by positivity
  set K := Metric.closedBall y₀ (2 * R) with hKdef
  have hK : K ⊆ (A.chart c).target :=
    (Metric.closedBall_subset_ball (by rw [hRdef]; linarith)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall y₀ (2 * R)).exists_bound_of_continuousOn
    ((hψc c).mono hK)
  set b : ℝ := (Real.pi * R ^ 2) ^ D with hbdef
  have hb : 0 < b := by positivity
  refine ⟨R, hR, ENNReal.ofReal (Real.exp M / 2 ^ D) * ENNReal.ofReal b⁻¹,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun H hH z hz => ?_⟩
  set h : (Fin D → ℂ) → ℂ := fun y => H c ((A.chart c).symm y) with hhdef
  have hzK : Metric.closedBall z R ⊆ K := by
    intro y hy
    rw [Metric.mem_closedBall] at hy hz ⊢
    linarith [dist_triangle y z y₀]
  have han : AnalyticOnNhd ℂ h (Metric.closedBall z R) := fun y hy =>
    hH.1 c c y ⟨hK (hzK hy), (A.chart c).map_target (hK (hzK hy))⟩
  have h1 := subMean hR han
  have h2 : ∫⁻ y in Metric.closedBall z R, ENNReal.ofReal (‖h y‖ ^ 2) ≤
      ∫⁻ y in K, ENNReal.ofReal (‖h y‖ ^ 2) := lintegral_mono_set hzK
  have h3 : ∫⁻ y in K, ENNReal.ofReal (‖h y‖ ^ 2) ≤
      ∫⁻ y in K, ENNReal.ofReal (Real.exp M / 2 ^ D) *
        ENNReal.ofReal (2 ^ D * ‖H c ((A.chart c).symm y)‖ ^ 2 *
          Real.exp (-ψ c ((A.chart c).symm y))) := by
    refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun y hy => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hψy : ψ c ((A.chart c).symm y) ≤ M := (le_abs_self _).trans (hM y hy)
    have he : 1 ≤ Real.exp M * Real.exp (-ψ c ((A.chart c).symm y)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h2D : (0 : ℝ) < 2 ^ D := by positivity
    have hs : 0 ≤ ‖h y‖ ^ 2 := by positivity
    calc ‖h y‖ ^ 2 ≤ ‖h y‖ ^ 2 * (Real.exp M * Real.exp (-ψ c ((A.chart c).symm y))) :=
          le_mul_of_one_le_right hs he
      _ = Real.exp M / 2 ^ D * (2 ^ D * ‖H c ((A.chart c).symm y)‖ ^ 2 *
            Real.exp (-ψ c ((A.chart c).symm y))) := by
          rw [hhdef]; field_simp
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h3
  have h4 := hD D U A L₂ L m ψ H hψ hH.2.1 c K Metric.isClosed_closedBall.measurableSet hK
  have h5 : ENNReal.ofReal (‖h z‖ ^ 2 * b) ≤
      ENNReal.ofReal (Real.exp M / 2 ^ D) * topNormSq A ψ H :=
    h1.trans (h2.trans (h3.trans (mul_le_mul_right h4 _)))
  have h6 : ENNReal.ofReal (‖h z‖ ^ 2) = ENNReal.ofReal (‖h z‖ ^ 2 * b) * ENNReal.ofReal b⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
  calc ENNReal.ofReal (‖H c ((A.chart c).symm z)‖ ^ 2) = ENNReal.ofReal (‖h z‖ ^ 2) := rfl
    _ ≤ ENNReal.ofReal (Real.exp M / 2 ^ D) * topNormSq A ψ H * ENNReal.ofReal b⁻¹ := by
        rw [h6]; exact mul_le_mul_left h5 _
    _ = _ := by ring
end GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
