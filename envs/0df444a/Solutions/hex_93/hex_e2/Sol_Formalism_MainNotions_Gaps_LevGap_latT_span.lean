-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.latT_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:05:27.472143+00:00
-- url     : https://prove2.me/submissions/25f880b2-c081-4670-93da-12a79fdd8c09

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Theorems.hex_fa.hex_9f.Thm_Formalism_MainNotions_Gaps_LevGap_diagLat_span
import Theorems.hex_74.hex_0b.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]
variable (σ : E →+* E) {i0 : n} {pz : 𝓞 E} {T : ℕ}
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (hz : (pz : E) ≠ 0) :
    Submodule.span E (latT i0 pz : Set (n → E)) = ⊤ := diagLat_span (vecAt_ne_zero hz)
end Formalism.MainNotions.Gaps.LevGap
