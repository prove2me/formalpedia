-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.subCoeffP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:06:48.89316+00:00
-- url     : https://prove2.me/submissions/f59f20f2-59b7-40b1-84b4-94480f52cfe6

import Definitions.hex_17.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_RowActTransv
import Definitions.hex_31.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamAddC
import Definitions.hex_af.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubCoeffP
import Theorems.hex_30.hex_6f.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_subCoeffP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.flipOneThree.Pf.QB
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : SubCoeffP := QB.subCoeffP
end Formalism.MainNotions.flipOneThree.Pf
