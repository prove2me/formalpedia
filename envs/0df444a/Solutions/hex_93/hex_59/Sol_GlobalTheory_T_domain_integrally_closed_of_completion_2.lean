-- Prove2me | solution 2 for GlobalTheory.T.domain_integrally_closed_of_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:44:10.112099+00:00
-- url     : https://prove2.me/submissions/17a1d17b-9126-42e8-8575-7d193614c154

import Mathlib
import Definitions.hex_ae.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainIntegrallyClosedOfCompletion
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_a3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainIntegrallyClosedOfCompletionStatement
import Theorems.hex_43.hex_80.Thm_GlobalTheory_isDomain_isIntegrallyClosed_of_adicCompletion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T : Type) [CommRing T] [IsLocalRing T] [IsNoetherianRing T], IsDomain (AdicCompletion (maximalIdeal T) T) → IsIntegrallyClosed (AdicCompletion (maximalIdeal T) T) → IsDomain T ∧ IsIntegrallyClosed T := by
  first | exact @GlobalTheory.isDomain_isIntegrallyClosed_of_adicCompletion | exact GlobalTheory.isDomain_isIntegrallyClosed_of_adicCompletion | (intros; apply GlobalTheory.isDomain_isIntegrallyClosed_of_adicCompletion <;> assumption)
end _root_.GlobalTheory.T
