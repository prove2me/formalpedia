-- Prove2me | solution 1 for Formalism.NOK.expNonzero_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:11:26.204876+00:00
-- url     : https://prove2.me/submissions/4131bb7b-304a-4f9f-ad96-f319c32800ed

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_ac.hex_84.Def_Formalism_GaussValuationBounds_GaussValueContraction_ExponentSumIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : ExpNonzero := by
  intro g b hg hgb x hx
  simp only [Finset.mem_union, Finset.mem_Icc] at hx
  omega
end Formalism.NOK
