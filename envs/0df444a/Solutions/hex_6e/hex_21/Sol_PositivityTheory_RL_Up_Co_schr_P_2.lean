-- Prove2me | solution 2 for PositivityTheory.RL.Up.Co.schr_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:27.305251+00:00
-- url     : https://prove2.me/submissions/7358fbd1-9d0c-4f90-a540-a07de9d6d836

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_76.hex_c2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieD
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Theorems.hex_31.hex_0c.Thm_PositivityTheory_RL_Up_realAd_one
import Theorems.hex_c8.hex_51.Thm_PositivityTheory_RL_Up_Co_P_apply
import Theorems.hex_5d.hex_2c.Thm_PositivityTheory_RL_Up_Co_pPart_vec
import Theorems.hex_ea.hex_da.Thm_PositivityTheory_RL_Up_Co_qPart_vec
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_6a.hex_2f.Thm_PositivityTheory_RL_Der_linForm_apply
import Theorems.hex_c2.hex_f1.Thm_PositivityTheory_RL_Der_schr_pure
import Theorems.hex_9f.hex_db.Thm_PositivityTheory_RL_Up_rhoS_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open PositivityTheory.RL.Up.Co
variable {l : Type} [Fintype l] (c : Co F κ l)
namespace PositivityTheory.RL.Up.Co
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {w : (κ → AF F) × (κ → AF F)} (hw : At (evI F) w) (f : Sch l)
    (g : (κ → Af F) → ℂ) : schr ψ w (pureA F (c.P f) g) = pureA F (c.P (rhoS (c.vec w) f)) g := by
  have ha : At (evI F) w.1 := fun a ha => congrArg Prod.fst (hw a ha)
  have hb : At (evI F) w.2 := fun a ha => congrArg Prod.snd (hw a ha)
  have := Der.schr_pure hψ ha hb (c.P f) g 1
  rw [realAd_one ha, realAd_one hb] at this
  rw [this]
  congr 1
  funext x
  rw [P_apply, rhoS_apply, Der.hl, phase, real_inner_comm (qPart _), pPart_vec, qPart_vec, c.pair, c.pair, one_smul,
    P_apply, map_add, Der.linForm_apply, Der.linForm_apply]
  congr 2
  push_cast
  ring
end PositivityTheory.RL.Up.Co
