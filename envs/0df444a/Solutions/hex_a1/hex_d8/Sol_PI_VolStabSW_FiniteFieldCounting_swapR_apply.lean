-- Prove2me | solution 1 for PI.VolStabSW.FiniteFieldCounting.swapR_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:12:46.856812+00:00
-- url     : https://prove2.me/submissions/0983e89b-7147-45dc-b95d-0b328e5d2560

import Mathlib
import Definitions.hex_f1.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFS
import Definitions.hex_c4.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open PI.VolStabSW.FiniteFieldCounting
namespace PI.VolStabSW.FiniteFieldCounting
theorem _root_.solution (k : Type) [Field k] (y : k × k) : FiniteFieldSplitting.swapR k y = y.swap := rfl
end PI.VolStabSW.FiniteFieldCounting
