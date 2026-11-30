-- Prove2me | solution 1 for volumeUnipotentOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:07.616279+00:00
-- url     : https://prove2.me/submissions/72f7476f-e53e-4485-80f8-d6baacaf8a50

import Mathlib
import Definitions.hex_a2.hex_42.Def_Formalism_PeriodIntegrals_VolNzeroOne
import Definitions.hex_b5.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NilpotentVolumeOne_VolumeDegenerateRankOne
import Definitions.hex_ae.hex_3d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolumeUnipotentOne
import Theorems.hex_2e.hex_77.Thm_PI_VolNzeroOne_W_volume_degenerate_rank_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.VolNzeroOne.VolumeUnipotentOneFrom := PI.VolNzeroOne.W.volume_degenerate_rank_one
