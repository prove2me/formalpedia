-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.diagLat_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:57:52.574154+00:00
-- url     : https://prove2.me/submissions/4f8e1b03-f21a-43f6-acbf-ca24e5771b8a

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat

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
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (a : n → E) : Module.Finite (𝓞 E) (diagLat a) :=
  Module.Finite.range (diagMap a)
end Formalism.MainNotions.Gaps.LevGap
