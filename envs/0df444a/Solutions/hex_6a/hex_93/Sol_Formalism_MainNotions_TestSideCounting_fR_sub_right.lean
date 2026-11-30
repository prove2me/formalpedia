-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.fR_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:25:42.747943+00:00
-- url     : https://prove2.me/submissions/b8d0e47d-0bd7-40de-9c10-5633899ec39e

import Definitions.hex_67.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_MemHdIff
import Definitions.hex_56.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FRSmulRight
import Theorems.hex_06.hex_56.Thm_Formalism_MainNotions_TestSideCounting_fR_sub_left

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
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)
variable {τ K : Type} [CommRing K]
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (f g g' : MvPolynomial τ K) : fockR f (g - g') = fockR f g - fockR f g' := by
  rw [fR_symm, fR_sub_left, fR_symm g, fR_symm g']
end Formalism.MainNotions.TestSideCounting
