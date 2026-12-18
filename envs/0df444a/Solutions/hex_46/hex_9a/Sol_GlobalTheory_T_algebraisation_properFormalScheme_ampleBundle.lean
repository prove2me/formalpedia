-- Prove2me | solution 1 for GlobalTheory.T.algebraisation_properFormalScheme_ampleBundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:04:18.147743+00:00
-- url     : https://prove2.me/submissions/bd276f88-136b-4f75-a17e-7e84d8d30c44

import Mathlib
import Definitions.hex_d9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraisationProperFormalSchemeAmpleBundle
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_8e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraisationProperFormalSchemeAmpleBundleStatement
import Theorems.hex_59.hex_7e.Thm_GlobalTheory_FormalAlg_formalAlgebraisation_schemes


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
theorem _root_.solution : GlobalTheory.Published.FormalAlgebraisation.Schemes := by
  first | exact @GlobalTheory.FormalAlg.formalAlgebraisation_schemes | exact GlobalTheory.FormalAlg.formalAlgebraisation_schemes | (intros; apply GlobalTheory.FormalAlg.formalAlgebraisation_schemes <;> assumption)
end _root_.GlobalTheory.T
