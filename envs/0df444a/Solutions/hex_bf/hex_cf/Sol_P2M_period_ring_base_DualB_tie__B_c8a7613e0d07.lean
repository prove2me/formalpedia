-- Prove2me | solution 1 for P2M_period_ring_base_DualB_tie__B_c8a7613e0d07
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:19:08.23348+00:00
-- url     : https://prove2.me/submissions/9c5c2359-7d49-4736-a537-f1a0427b2a1f

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_f2.hex_97.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_TieQB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base period_ring_base.DualB
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} (T : LocTied6 l P AI)
namespace period_ring_base.DualB
theorem _root_.solution (g : _root_.period_ring_base.GQ l) (b : P.R.B) : T.eB (P.actQ g b) = period_ring_base.σB g (T.eB b) := T.actB g b
end period_ring_base.DualB
