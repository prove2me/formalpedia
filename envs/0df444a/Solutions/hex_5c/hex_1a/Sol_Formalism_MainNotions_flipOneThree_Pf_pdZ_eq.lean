-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.pdZ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:42:38.636906+00:00
-- url     : https://prove2.me/submissions/da822107-eb5a-4995-998d-5a366dd9156b

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_4f.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
import Theorems.hex_4d.hex_90.Thm_Formalism_MainNotions_flipOneThree_Pf_mul_pdW_apply_eq_apply_rev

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
theorem _root_.solution : pdZ A r = (genY A r).adjugate.transpose * pdW A r := by
  ext i j
  rw [mul_pdW_apply_eq_apply_rev]
  rfl
end Formalism.MainNotions.flipOneThree.Pf
