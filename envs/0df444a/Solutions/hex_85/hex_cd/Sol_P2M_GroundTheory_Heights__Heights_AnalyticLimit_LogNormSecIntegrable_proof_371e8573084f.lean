-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormSecIntegrable_proof_371e8573084f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:04:00.270759+00:00
-- url     : https://prove2.me/submissions/1f635cdd-73bb-47d6-9d3d-29ca2a9e0d83

import Mathlib
import Definitions.hex_87.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLogNormSecIntegrable
import Definitions.hex_07.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeN
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_12.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormSecIntegrable
import Theorems.hex_fb.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_abs_log_mul_exp_le_084544b600c8
import Theorems.hex_15.hex_48.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_logAbsLocInt__55b1400e9a63
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection MIntegrable logNormSec locDens
  locDensCont)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace LogNormSecIntegrable
theorem _root_.solution : LogNormSecIntegrable.Statement := by
  intro D X _ A L s hL hs _ Φ hΦ j K hK hKc
  refine LocallyIntegrableOn.integrableOn_compact_subset ?_ hK hKc
  intro u0 hu0
  set c := A.chart j with hc
  set p := c.symm u0
  set V := c.target ∩ c.symm ⁻¹' L.U p with hVdef
  have hV : IsOpen V := c.isOpen_inter_preimage_symm (L.isOpen_U p)
  have hu0V : u0 ∈ V := ⟨hu0, L.mem_U p⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV u0 hu0V
  set B := Metric.closedBall u0 (r / 2) with hBdef
  have hBV : B ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  refine ⟨B, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (by linarith)), ?_⟩
  set f : (Fin D → ℂ) → ℂ := s p ∘ c.symm with hfdef
  have hf : AnalyticOnNhd ℂ f V := hs.1 p j
  set φ : (Fin D → ℂ) → ℝ := L.φ p ∘ c.symm with hφdef
  have hφc : ContinuousOn φ V := (hL.1 p j).continuousOn
  have hF : ∀ u ∈ V, logNormSec L s (c.symm u) = Real.log (‖f u‖ * Real.exp (-φ u)) := fun u hu =>
    congrArg Real.log (hs.2 _ p _ ⟨L.mem_U _, hu.2⟩)
  have hDc : ContinuousOn (locDens A Φ j) B :=
    (locDensCont A Φ hΦ j).mono (hBV.trans Set.inter_subset_left)
  obtain ⟨M, hM⟩ := hBc.exists_bound_of_continuousOn hDc
  have hlogf : IntegrableOn (fun u => Real.log ‖f u‖) B :=
    (ReciprocityTheory.ChartRestriction.G.Geo.logAbsLocInt' D V f hV hf).integrableOn_compact_subset hBV hBc
  have hφi : IntegrableOn φ B := (hφc.mono hBV).integrableOn_compact hBc
  have hfc : ContinuousOn f B := fun u hu => (hf u (hBV hu)).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun u => Real.log (‖f u‖ * Real.exp (-φ u)) *
      locDens A Φ j u) (volume.restrict B) := by
    have h1 : AEStronglyMeasurable (fun u => ‖f u‖ * Real.exp (-φ u)) (volume.restrict B) :=
      (hfc.norm.mul (Real.continuous_exp.comp_continuousOn (hφc.mono hBV).neg)).aestronglyMeasurable
        hBm
    exact (Real.measurable_log.comp_aemeasurable h1.aemeasurable).aestronglyMeasurable.mul
      (hDc.aestronglyMeasurable hBm)
  have hint : IntegrableOn (fun u => Real.log (‖f u‖ * Real.exp (-φ u)) * locDens A Φ j u) B := by
    refine Integrable.mono' ((hlogf.norm.add hφi.norm).mul_const M) hmeas ?_
    refine ae_restrict_of_forall_mem hBm fun u hu => ?_
    rw [norm_mul]
    have hb := abs_log_mul_exp_le (-φ u) (norm_nonneg (f u))
    rw [abs_neg] at hb
    simp only [Real.norm_eq_abs] at hb ⊢
    exact mul_le_mul hb (hM u hu) (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine hint.congr_fun (fun u hu => ?_) hBm
  simp only
  rw [hF u (hBV hu)]
end LogNormSecIntegrable
end GroundTheory.Heights₂.Heights.AnalyticLimit
