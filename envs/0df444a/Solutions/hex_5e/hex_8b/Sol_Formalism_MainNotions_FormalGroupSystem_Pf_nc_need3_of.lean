-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nc_need3_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:00:18.939971+00:00
-- url     : https://prove2.me/submissions/a2da7893-bdb4-41ba-9eb1-e0929ab89723

import Definitions.hex_14.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalFamilyOfThreshold
import Definitions.hex_d4.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeNeedPrice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (C₀ : ℝ) (hS : nd_NeedSize) (hP : PriceBound C₀) : nc_Need3 C₀ :=
  fun D L X Y K _ _ h3 h4 hSz hT hL u w hg hlog t0 ht0 j hj =>
    ⟨hS D L X Y hSz hT hL u w hg hlog t0 ht0 j hj, hP D L X Y K h3 h4 hSz hT hL u w hg hlog t0 ht0 j hj⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
