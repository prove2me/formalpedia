-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.Conv.cw_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:17:04.542564+00:00
-- url     : https://prove2.me/submissions/e3b6fc2e-8413-4db2-ae1a-baab63bbf574

import Mathlib
import Definitions.hex_37.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RcCongr
import Definitions.hex_ad.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_Nonzero
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Definitions.hex_bc.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RightConn
import Definitions.hex_66.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_IntegralRestrictC
import Theorems.hex_90.hex_7a.Thm_PositivityTheory_Rg_Sw_HSt_GRH_isCompact_preimage_mR
import Theorems.hex_86.hex_f2.Thm_PositivityTheory_Rg_Sw_HSt_Conv_tw_support
import Theorems.hex_ab.hex_ab.Thm_PositivityTheory_Rg_Sw_HSt_Conv_continuous_twR
import Theorems.hex_57.hex_be.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_weight_factor
import Theorems.hex_ff.hex_c7.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_hLoc
import Theorems.hex_ef.hex_42.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_hLoc_pos
import Theorems.hex_47.hex_77.Thm_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_slit
import Theorems.hex_07.hex_97.Thm_PositivityTheory_Rg_Sw_AbsSt_holParam
import Theorems.hex_40.hex_54.Thm_PositivityTheory_Rg_Sw_HSt_Conv_integral_restrict_C
import Theorems.hex_06.hex_fc.Thm_PositivityTheory_Rg_Sw_HSt_Conv_tw_zero_off
import Theorems.hex_ea.hex_de.Thm_PositivityTheory_Rg_Sw_AbsSt_detU1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.Conv
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.GRH
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {m : ℕ} {e : ℤ} (ν : Measure (GR n)) (μK : Measure (KR n)) {β : M2 n → ℝ}
theorem solution [ν.IsHaarMeasure] [μK.IsHaarMeasure] (hβc : Continuous β) (hβs : HasCompactSupport β) :
    Differentiable ℂ fun w => cw m e ν μK β w := by
  have hC : IsCompact ((mR : GR n → M2 n) ⁻¹' tsupport (tw m e μK β)) :=
    PositivityTheory.Rg.Sw.HSt.GRH.isCompact_preimage_mR
      (PositivityTheory.Rg.Sw.HSt.Conv.tw_support m e μK hβs)
  haveI : IsFiniteMeasure (ν.restrict ((mR : GR n → M2 n) ⁻¹' tsupport (tw m e μK β))) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hcont : Continuous fun u : GR n => tw m e μK β (mR u) :=
    PositivityTheory.Rg.Sw.HSt.Conv.continuous_twR μK hβc
  have continuous_phi₂ : Continuous fun p : GR n × ℂ => phi m e p.2 p.1 := by
    unfold phi
    refine ((PositivityTheory.Rg.Sw.AbsSt.Vac.continuous_weight_factor PositivityTheory.Rg.Sw.AbsSt.detU1 m 0 e).comp continuous_fst).mul ?_
    exact (Complex.continuous_ofReal.comp ((PositivityTheory.Rg.Sw.AbsSt.Vac.continuous_hLoc PositivityTheory.Rg.Sw.AbsSt.detU1).comp continuous_fst)).cpow continuous_snd
      fun p => PositivityTheory.Rg.Sw.HSt.Conv.hLoc_slit p.1
  have differentiable_phi : ∀ u : GR n, Differentiable ℂ fun w => phi m e w u := by
    intro u
    unfold phi
    have h0 : ((hLoc u : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (PositivityTheory.Rg.Sw.AbsSt.Vac.hLoc_pos PositivityTheory.Rg.Sw.AbsSt.detU1 u).ne'
    exact (differentiable_const _).mul (differentiable_id.const_cpow (Or.inl h0))
  have key := PositivityTheory.Rg.Sw.AbsSt.holParam (GR n)
    (ν.restrict ((mR : GR n → M2 n) ⁻¹' tsupport (tw m e μK β)))
    ((mR : GR n → M2 n) ⁻¹' tsupport (tw m e μK β)) hC
    (by rw [Measure.restrict_apply' hC.isClosed.measurableSet]; simp) univ
    (fun u w => phi m e w u * tw m e μK β (mR u)) isOpen_univ
    (by
      refine Continuous.continuousOn ?_
      exact (continuous_phi₂.comp (continuous_fst.prodMk continuous_snd)).mul
        (hcont.comp continuous_fst))
    (fun u _ => ((differentiable_phi u).mul_const _).differentiableOn)
  have heq : (fun w => cw m e ν μK β w) =
      fun w => ∫ u, phi m e w u * tw m e μK β (mR u) ∂(ν.restrict ((mR : GR n → M2 n) ⁻¹' tsupport (tw m e μK β))) := by
    funext w
    exact PositivityTheory.Rg.Sw.HSt.Conv.integral_restrict_C ν μK _
      (fun u hu => by rw [PositivityTheory.Rg.Sw.HSt.Conv.tw_zero_off μK hu, mul_zero])
  rw [heq]
  exact differentiableOn_univ.mp key.1
