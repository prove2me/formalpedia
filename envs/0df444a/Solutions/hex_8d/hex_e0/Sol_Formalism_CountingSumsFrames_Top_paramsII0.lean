-- Prove2me | solution 1 for Formalism.CountingSumsFrames.Top.paramsII0
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T14:06:56.141771+00:00
-- url     : https://prove2.me/submissions/0278fc80-68cc-48bc-b3e0-d57aa7566c2d

import Definitions.hex_fe.hex_7f.Def_Formalism_PolynomialDimension_MultinomialDepth_SecondParameterSizeBoundsHolds
import Definitions.hex_ec.hex_68.Def_Formalism_PolynomialDimension_MultinomialDepth_SecondParameterSlackBoundsHolds
import Definitions.hex_b0.hex_ac.Def_Formalism_PolynomialDimension_MultinomialDepth_FrameMultinomialBoundHolds
import Definitions.hex_8b.hex_11.Def_Formalism_PolynomialDimension_MultinomialDepth_ParamsI
import Definitions.hex_67.hex_3f.Def_Formalism_PolynomialDimension_MultinomialDepth_IntervalCleanDepthBound
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Theorems.hex_6e.hex_23.Thm_Formalism_CountingSumsFrames_secondParameterSizeBounds_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Top
namespace Formalism.CountingSumsFrames.Top
theorem _root_.solution : Formalism.CountingSumsFrames.ParamsII0 := Formalism.CountingSumsFrames.secondParameterSizeBounds_holds
end Formalism.CountingSumsFrames.Top
