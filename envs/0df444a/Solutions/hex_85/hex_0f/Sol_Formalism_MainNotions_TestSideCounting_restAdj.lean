-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:31:04.762323+00:00
-- url     : https://prove2.me/submissions/60c97034-7295-430f-bc2d-0a10af4ed7ba

import Definitions.hex_6c.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4a.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RowGenCoeffZero
import Theorems.hex_24.hex_3e.Thm_Formalism_MainNotions_TestSideCounting_RE_eq_rowDiv
import Theorems.hex_3f.hex_06.Thm_Formalism_L2_G_Model_TS_Top_fockRRowDivAdj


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
theorem _root_.solution : RestAdj := by
  intro K _ k a b P Q
  rw [RE_eq_rowDiv, RE_eq_rowDiv]
  exact Formalism.L2.G.Model.TS.Top.fockRRowDivAdj K k k a b 1 P Q
end Formalism.MainNotions.TestSideCounting
