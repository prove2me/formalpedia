-- Prove2me | solution 1 for PI.VolStabS.FiniteThetaCoordinates.norm_piW_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:37:07.232756+00:00
-- url     : https://prove2.me/submissions/feb154d5-121a-436e-9566-7e6113dbabb0

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_37.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.FiniteThetaCoordinates
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F]
namespace PI.VolStabS.FiniteThetaCoordinates
theorem _root_.solution (w : InfinitePlace F) (x : F) : ‖piW F w (algebraMap F (AF F) x)‖ = w x := by
  rw [AlgHom.commutes]
  exact InfinitePlace.Completion.norm_coe w _
end PI.VolStabS.FiniteThetaCoordinates
