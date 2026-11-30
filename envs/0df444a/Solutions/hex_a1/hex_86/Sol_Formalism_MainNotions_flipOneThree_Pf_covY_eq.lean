-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.covY_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:57:01.622064+00:00
-- url     : https://prove2.me/submissions/2669db71-e2e8-4314-a31a-048fa61f1bc6

import Definitions.hex_6e.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ModelIdentificationOfExplicitMap
import Definitions.hex_d9.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ShapeCovering_CovWeyl
import Definitions.hex_1f.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ShapeCovering_CovDet
import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (K : Type) [Field K] (m : ℕ) : ShapeCovering.covY K m = covY K m := rfl
end Formalism.MainNotions.flipOneThree.Pf
