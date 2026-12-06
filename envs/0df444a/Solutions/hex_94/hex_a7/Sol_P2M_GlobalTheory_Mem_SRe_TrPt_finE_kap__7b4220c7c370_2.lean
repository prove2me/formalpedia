-- Prove2me | solution 2 for P2M_GlobalTheory_Mem_SRe_TrPt_finE_kap__7b4220c7c370
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:45:17.249844+00:00
-- url     : https://prove2.me/submissions/06675204-adaf-4971-ac7a-cf46d94b58a2

import Mathlib
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodAtOfFixRed
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateMaximalCompactMemParahoricLevel
import Definitions.hex_e5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteUnitarySelfDualFrameToBaseLatticeFra
import Definitions.hex_1f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubOneIffEntries
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CrdLatEqLatFrame
import Definitions.hex_23.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceCoverProd
import Definitions.hex_0d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRadicalSpanGMul
import Definitions.hex_e0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperLeftBlockEqOneIffOfFullRank
import Theorems.hex_35.hex_c3.Thm_P2M_GlobalTheory_Mem_SRe_TrPt_iotaX_symm_eq__5507798341a1
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_47.hex_13.Thm_Formalism_L2_SG_EvalTIota_finE_brg_i
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.TrPt
open Formalism.L2.SG.RowsJoinPinned (castGA)
variable {D : D7}
namespace GlobalTheory.Mem.SRe.TrPt
theorem _root_.solution (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (t : GA D (Yc D 0))
    (k : X.B.I.Gf) :
    finE (Yc D 0) (kap X h t k) = (finE (Yc D 0) t)⁻¹ * kmatI (castGA h (1, k)).2 * finE (Yc D 0) t := by
  have e0 : kap X h t k = (t⁻¹ * (show GA D (Yc D 0) from (iotaX X h).symm (1, k)) * t) := rfl
  rw [e0, map_mul, map_mul, map_inv]
  congr 2
  have e : (iotaX X h).symm (1, k) = (Formalism.IndefR.RationalEmbedding.iota D).symm (castGA h (1, k)) := iotaX_symm_eq' h (1, k)
  rw [e]
  exact Formalism.L2.SG.EvalTIota.finE_brg_i (castGA h (1, k))
end GlobalTheory.Mem.SRe.TrPt
