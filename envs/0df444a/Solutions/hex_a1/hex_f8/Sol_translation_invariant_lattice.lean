-- Prove2me | solution 1 for translation_invariant_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:21.853423+00:00
-- url     : https://prove2.me/submissions/0567a876-a0c8-48df-acdd-50368980651a

import Mathlib
import Definitions.hex_6f.hex_e2.Def_Formalism_PeriodIntegrals_LatDefs
import Definitions.hex_1f.hex_e5.Def_Formalism_PeriodIntegrals_TransInvLat
import Definitions.hex_dd.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TranslationInvariantLattice_TransInvLatMain
import Definitions.hex_6f.hex_18.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransInvLat
import Theorems.hex_fd.hex_ba.Thm_PI_TransInvLatW_transInvLat_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.TransInvLat := PI.TransInvLatW.transInvLat_main
