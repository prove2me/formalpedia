-- Prove2me | solution 1 for GlobalTheory.T.lattice_fourth_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:41:39.180993+00:00
-- url     : https://prove2.me/submissions/f3a45fc8-d0f6-4bc2-a02e-78705847955c

import Mathlib
import Definitions.hex_4d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFourthProperty
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFourthPropertyStatement
import Theorems.hex_7e.hex_70.Thm_GlobalTheory_CompanionTheory_UnitLattice_cstable_iff_and_twCent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.D0a → PositivityTheory.Rg.Tf.Loc.A1 → PositivityTheory.Rg.Tf.Loc.L4 := by
  first | exact @GlobalTheory.CompanionTheory.UnitLattice.cstable_iff_and_twCent | exact GlobalTheory.CompanionTheory.UnitLattice.cstable_iff_and_twCent | (intros; apply GlobalTheory.CompanionTheory.UnitLattice.cstable_iff_and_twCent <;> assumption)
end _root_.GlobalTheory.T
