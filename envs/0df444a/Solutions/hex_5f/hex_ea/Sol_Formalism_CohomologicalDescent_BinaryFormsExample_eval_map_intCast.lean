-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.eval_map_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:41:13.977089+00:00
-- url     : https://prove2.me/submissions/3cb2be7e-a39d-41dd-b65a-11736d86fed6

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution {A : Type} [CommRing A] (f : ℤ[X]) (c : ℤ) :
    (f.map (Int.castRingHom A)).eval (c : A) = ((f.eval c : ℤ) : A) := by
  rw [eval_map, show (c : A) = Int.castRingHom A c from rfl, eval₂_at_apply]
  rfl
end Formalism.CohomologicalDescent.BinaryFormsExample
