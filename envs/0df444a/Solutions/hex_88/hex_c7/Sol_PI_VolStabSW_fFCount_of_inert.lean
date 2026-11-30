-- Prove2me | solution 1 for PI.VolStabSW.fFCount_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:14:34.534815+00:00
-- url     : https://prove2.me/submissions/88d10632-6be3-4a6f-a3a0-ebc15301a025

import Mathlib
import Definitions.hex_f1.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFS
import Definitions.hex_c4.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFT
import Theorems.hex_3d.hex_c0.Thm_PI_VolStabSW_fFCount_of
import Theorems.hex_83.hex_10.Thm_PI_VolStabSW_fFSplit_holds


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
namespace PI.VolStabSW
theorem _root_.solution (hI : FFInert) : FFCount := fFCount_of fFSplit_holds hI
end PI.VolStabSW
