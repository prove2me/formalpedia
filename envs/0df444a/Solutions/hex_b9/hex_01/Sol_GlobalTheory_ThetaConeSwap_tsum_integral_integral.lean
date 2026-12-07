-- Prove2me | solution 1 for GlobalTheory.ThetaConeSwap.tsum_integral_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:45.345257+00:00
-- url     : https://prove2.me/submissions/8329dbdd-ac96-4555-9b3d-a56e8fad43b0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Definitions.hex_9b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralIdeleMajorantFinite
import Definitions.hex_6c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatible
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralFinite
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaConeSwap
namespace GlobalTheory.ThetaConeSwap
theorem _root_.solution {ι K L : Type} [Countable ι] [MeasurableSpace K] [MeasurableSpace L] (μK : Measure K)
    [IsFiniteMeasure μK] (μ : Measure L) [SFinite μ] (f : ι → K → L → ℂ) (hm : ∀ i, Measurable (Function.uncurry (f i)))
    (b : L → ENNReal) (hb : ∀ k l, ∑' i, ‖f i k l‖ₑ ≤ b l) (hI : ∫⁻ l, b l ∂μ < ⊤) :
    ∑' i, ∫ k, ∫ l, f i k l ∂μ ∂μK = ∫ k, ∫ l, ∑' i, f i k l ∂μ ∂μK := by
  have h1 : ∀ k, ∑' i, ∫⁻ l, ‖f i k l‖ₑ ∂μ ≤ ∫⁻ l, b l ∂μ := fun k => by
    rw [← lintegral_tsum fun i => ((hm i).of_uncurry_left (x := k)).enorm.aemeasurable]
    exact lintegral_mono (hb k)
  have h2 : ∀ i, StronglyMeasurable fun k => ∫ l, f i k l ∂μ := fun i =>
    (hm i).stronglyMeasurable.integral_prod_right
  rw [← integral_tsum (fun i => (h2 i).aestronglyMeasurable)]
  · refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    exact (integral_tsum (fun i => ((hm i).of_uncurry_left (x := k)).aestronglyMeasurable)
      ((h1 k).trans_lt hI).ne).symm
  · rw [← lintegral_tsum fun i => (h2 i).measurable.enorm.aemeasurable]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => ∫⁻ l, b l ∂μ) fun k => ?_) ?_)
    · exact (ENNReal.tsum_le_tsum fun i => enorm_integral_le_lintegral_enorm _).trans (h1 k)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top hI (measure_lt_top _ _)
end GlobalTheory.ThetaConeSwap
