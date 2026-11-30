-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:31:41.5404+00:00
-- url     : https://prove2.me/submissions/7eb8de62-e060-4c33-a9eb-7306031b26e0

import Definitions.hex_6c.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4a.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RowGenCoeffZero
import Theorems.hex_24.hex_3e.Thm_Formalism_MainNotions_TestSideCounting_RE_eq_rowDiv
import Theorems.hex_48.hex_a4.Thm_Formalism_GradedWeylDivisibility_rowDivStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model.TS (fockR)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution : RestStab := by
  intro K _ _ k ν a b P hP
  rw [RE_eq_rowDiv]
  exact rowDivStable K k k ν a b 1 P hP
end Formalism.MainNotions.TestSideCounting
