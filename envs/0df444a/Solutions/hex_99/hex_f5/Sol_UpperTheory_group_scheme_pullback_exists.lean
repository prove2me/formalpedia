-- Prove2me | solution 1 for UpperTheory.group_scheme_pullback_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:55:06.009402+00:00
-- url     : https://prove2.me/submissions/9a18bdba-708f-4cbc-86bc-4021e848d29b

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_8b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelBaseChangeUniv
import Definitions.hex_af.hex_07.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_GroupSchemePullbackExists
import Theorems.hex_35.hex_4d.Thm_GlobalTheory_UPel_HT_Gen_BaseChange_exists_gObjMap_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.Int.Geo
namespace UpperTheory
theorem _root_.solution :
    GPull := by
  intro G R _ _ gb N X X' s e o
  exact GlobalTheory.UPel.HT.Gen.BaseChange.exists_gObjMap_pull e o
end UpperTheory
