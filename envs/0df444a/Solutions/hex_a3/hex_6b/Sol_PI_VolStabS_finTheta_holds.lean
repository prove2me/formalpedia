-- Prove2me | solution 1 for PI.VolStabS.finTheta_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:18:54.814366+00:00
-- url     : https://prove2.me/submissions/732bbb40-0bdb-43ac-ae17-1a84f22018c9

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_37.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
import Theorems.hex_a8.hex_bf.Thm_PI_VolStabS_FiniteThetaCoordinates_finite_of_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace PI.VolStabS
theorem _root_.solution : FinTheta := by
  intro F E _ _ _ _ _ σ _ M J _ _ _ a _ _ X0 hT _ Φ hΦ h
  exact FiniteThetaCoordinates.finite_of_adm Φ hΦ _
end PI.VolStabS
