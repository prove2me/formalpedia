-- Prove2me | solution 2 for GlobalTheory.PsCo.Pcd.stLim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:29.332155+00:00
-- url     : https://prove2.me/submissions/41148f70-8197-4373-92d9-67bd0ad914d2

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Definitions.hex_f0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StR
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDen
import Definitions.hex_67.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDiagReNonneg
import Definitions.hex_53.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StExpDeriv
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
import Definitions.hex_f9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StConstHolds
import Mathlib
import Definitions.hex_5d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFamF
import Theorems.hex_0d.hex_bb.Thm_GlobalTheory_PsCo_Pcd_stLim_of
import Theorems.hex_89.hex_23.Thm_GlobalTheory_PsCo_Pc3_stConst_holds
import Theorems.hex_07.hex_2b.Thm_GlobalTheory_PsCo_Pc3_stEB
import Theorems.hex_38.hex_10.Thm_GlobalTheory_PsCo_Pc3_stExpDeriv
import Theorems.hex_93.hex_83.Thm_GlobalTheory_PsCo_Pc3_stExpLow
import Theorems.hex_c3.hex_db.Thm_GlobalTheory_PsCo_Pc3_stPolar
import Theorems.hex_91.hex_60.Thm_GlobalTheory_PsCo_Pc3_stR
import Theorems.hex_a6.hex_4c.Thm_GlobalTheory_PsCo_Pcd_stConjLow
import Theorems.hex_0a.hex_15.Thm_GlobalTheory_PsCo_Pcd_stFamBlow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pcd
namespace GlobalTheory.PsCo.Pcd
theorem _root_.solution : GlobalTheory.PsCo.Pc1.StLim :=
  stLim_of GlobalTheory.PsCo.Pc3.stEB GlobalTheory.PsCo.Pc3.stR GlobalTheory.PsCo.Pc3.stPolar GlobalTheory.PsCo.Pc3.stExpLow GlobalTheory.PsCo.Pc3.stExpDeriv GlobalTheory.PsCo.Pcd.stConjLow GlobalTheory.PsCo.Pcd.stFamBlow GlobalTheory.PsCo.Pc3.stConst_holds
end GlobalTheory.PsCo.Pcd
