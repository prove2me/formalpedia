-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.det_chamberCoords_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:47:40.573279+00:00
-- url     : https://prove2.me/submissions/4e5edca9-e07a-41ae-b93c-9ec9673aa104

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Theorems.hex_80.hex_9e.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction
variable (m : ℕ)
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution : LinearMap.det (chamberCoords m) ≠ 0 :=
  (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2
    (LinearMap.ker_eq_bot.2 (chamberCoords_injective m)))).ne_zero
end GroundTheory.Automorphic.Reduction
