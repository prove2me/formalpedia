-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.pRam_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:10:31.159715+00:00
-- url     : https://prove2.me/submissions/eb73e259-389d-465b-8772-7f0cc3bb5e59

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_df.hex_d3.Thm_PositivityTheory_ThK_SplitLoc_shellSum_of_KO
import Theorems.hex_b3.hex_74.Thm_PositivityTheory_ThK_SplitLoc_comp_SB
import Theorems.hex_91.hex_7d.Thm_PositivityTheory_ThK_SplitLoc_exists_bump
import Theorems.hex_95.hex_27.Thm_PositivityTheory_ThK_SplitLoc_upperProjection_right_inverse
import Theorems.hex_0c.hex_41.Thm_P2M_PositivityTheory_ThK_SplitLoc_HidaSetting_cond__9190c9a645fd
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_6c.hex_8d.Thm_GlobalTheory_SplitFlip_apow_ne_zero
import Theorems.hex_25.hex_11.Thm_GlobalTheory_SplitFlip_bigZetaIntegral_eq
import Theorems.hex_79.hex_2a.Thm_P2M_GlobalTheory_SplitFlip_IsRightTranslationIsometric_cond__7d1c9e0e004a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k] {a a' : ℕ} {ϖ : kˣ} {α β ν : kˣ →* ℂˣ}
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution (H : HidaSetting a a' ϖ α β ν) : ∃ Φ ∈ SB _, pRam a a' ϖ ν β Φ ≠ 0 := by
  obtain ⟨e, he⟩ := H.condν
  obtain ⟨Φ, hΦ, h0, h1⟩ := exists_bump (haarVol (KO k (Fin a))) he ((Fintype.card (Fin (a + a')) : ℂ) / 2)
    (upperProjection_right_inverse (a' := a') (invT 1))
  refine ⟨Φ, hΦ, fun h => h1 ?_⟩
  have := congrFun h 1
  rw [pRam, bigZetaIntegral_eq, bigF, shellSum_of_KO _ H.unif he _ (comp_SB (upperProjection_right_inverse _) hΦ) h0, Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (Units.ne_zero _) (apow_ne_zero _ _))
end PositivityTheory.ThK.SplitLoc
