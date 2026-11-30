-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.pdW_det_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:49:46.477909+00:00
-- url     : https://prove2.me/submissions/59a39201-98e2-4de9-8552-a131e59f53c2

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_4f.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
import Theorems.hex_6e.hex_ee.Thm_Formalism_MainNotions_flipOneThree_Pf_pdW_sq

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
variable (A : Type) [CommRing A] (r : ℕ)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : (pdW A r).det * (pdW A r).det = 1 := by
  rw [← Matrix.det_mul, pdW_sq, Matrix.det_one]
end Formalism.MainNotions.flipOneThree.Pf
