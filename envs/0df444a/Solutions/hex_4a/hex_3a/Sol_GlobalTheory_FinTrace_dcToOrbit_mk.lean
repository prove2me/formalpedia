-- Prove2me | solution 1 for GlobalTheory.FinTrace.dcToOrbit_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:41.243145+00:00
-- url     : https://prove2.me/submissions/91fc83b8-4a24-4c0e-8aff-46e18ece0631

import Mathlib
import Definitions.hex_5b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEquivLocPart
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantsMonomialApproximation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.FinTrace
namespace GlobalTheory.FinTrace
theorem _root_.solution (G : Type) [Group G] (H K : Subgroup G) (g : G) :
    dcToOrbit G H K (Quotient.mk _ g) = Quotient.mk _ (QuotientGroup.mk g : G ⧸ K) := rfl
end GlobalTheory.FinTrace
