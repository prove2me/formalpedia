-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restTSX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:13.515625+00:00
-- url     : https://prove2.me/submissions/f71fe020-59f1-4d76-8934-475d81ca6998

import Definitions.hex_d9.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
import Definitions.hex_8c.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FormCoreSKXOf
import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
import Theorems.hex_32.hex_eb.Thm_Formalism_L2_G_Model_test_side_explicit_identification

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
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution : RestTSX := Formalism.L2.G.Model.test_side_explicit_identification
end Formalism.MainNotions.TestSideCounting
