-- Prove2me | solution 1 for GlobalTheory.T.coefLattice_indep_coefMap_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:18:21.373694+00:00
-- url     : https://prove2.me/submissions/40366dfd-1b2b-489f-838f-2aae4da7c252

import Mathlib
import Definitions.hex_2d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefLatticeIndepCoefMapProof
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefLatticeIndepCoefMapProofStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_53.hex_f7.Thm_GlobalTheory_CoefIndepProof_coefIndep
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.BaseCmp.CoefIndep := by
  first | exact @GlobalTheory.CoefIndepProof.coefIndep | exact GlobalTheory.CoefIndepProof.coefIndep | (intros; apply GlobalTheory.CoefIndepProof.coefIndep <;> assumption)
end _root_.GlobalTheory.T
