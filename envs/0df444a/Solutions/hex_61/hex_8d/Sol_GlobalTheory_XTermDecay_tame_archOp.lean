-- Prove2me | solution 1 for GlobalTheory.XTermDecay.tame_archOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:26:55.107586+00:00
-- url     : https://prove2.me/submissions/0e4a768f-b7c4-489d-b262-f032349fc7c9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSmulSemi
import Definitions.hex_10.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBoundStatement
import Definitions.hex_11.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBoundStatement
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpanStatement
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSchwartzFiniteValuesStatement
import Definitions.hex_0f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOneStatement
import Definitions.hex_f2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExistsStatement
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Theorems.hex_37.hex_57.Thm_GlobalTheory_XTermDecay_exists_trL_bound
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_31.hex_90.Thm_GlobalTheory_DiffDecay_tame_heisOp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_d3.hex_96.Thm_GlobalTheory_HeisSchA_trL_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_fc.hex_33.Thm_GlobalTheory_NormSignInert_norm_neg
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2b.hex_bc.Thm_GlobalTheory_T_schwartz_character_seminorm_bound
import Theorems.hex_2d.hex_a0.Thm_GlobalTheory_T_schwartz_translation_seminorm_bound
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
open GlobalTheory GlobalTheory.XTermDecay
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.XTermDecay
theorem _root_.solution : Tame (archOp (F := F) (κ := κ)) := by
  obtain ⟨c, hc, hb⟩ := exists_trL_bound (F := F) (κ := κ)
  set η := ‖qA (⅟(2 : AF F))‖
  have hη : 0 ≤ η := norm_nonneg _
  refine tame_heisOp (GlobalTheory.T.schwartz_translation_seminorm_bound _) (GlobalTheory.T.schwartz_character_seminorm_bound _) _ _ _ (1 + c + c * η) (by nlinarith) (fun w => ?_) (fun w => ?_)
    fun w => norm_fst_le w
  · rw [norm_neg]
    have := norm_snd_le w
    refine (hb _).trans ?_
    gcongr
    nlinarith
  · rw [abs_neg, ← smul_eq_mul, ← smul_dotProduct, ← trL_apply, ← Real.norm_eq_abs]
    have h1 := norm_fst_le w
    have h2 := norm_snd_le w
    calc _ ≤ ‖trL w.2‖ * ‖qA (⅟(2 : AF F)) • w.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c * ‖w‖) * (η * ‖w‖) := by
        gcongr
        · exact (hb _).trans (by gcongr)
        · exact (norm_smul_le _ _).trans (by gcongr)
      _ = c * η * ‖w‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
end GlobalTheory.XTermDecay
