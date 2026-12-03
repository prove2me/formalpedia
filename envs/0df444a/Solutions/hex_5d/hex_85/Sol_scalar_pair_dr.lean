-- Prove2me | solution 1 for scalar_pair_dr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:22.288153+00:00
-- url     : https://prove2.me/submissions/e9e72959-ff9c-4001-b70b-24a0d61a29f3

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_4a.hex_ab.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalarPairDr
import Theorems.hex_a4.hex_4d.Thm_PI_ScalarPairDr_W_scalarDr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) : PI.ScalarPairDr.ScalarDr D u u' :=
  PI.ScalarPairDr.W.scalarDr D u u'
