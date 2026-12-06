-- Prove2me | solution 2 for GlobalTheory.T.liftingTheorem_phiModules_exact_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:00:20.35903+00:00
-- url     : https://prove2.me/submissions/6ffc4523-c7a4-4f18-98da-7df707cae34f

import Mathlib
import Definitions.hex_6d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftingTheoremPhiModulesExactTriple
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftingTheoremPhiModulesExactTripleStatement
import Theorems.hex_98.hex_50.Thm_GlobalTheory_InertiaEigenvalues_lifting_along_exact_triple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.Lifting := by
  first | exact @GlobalTheory.InertiaEigenvalues.lifting_along_exact_triple | exact GlobalTheory.InertiaEigenvalues.lifting_along_exact_triple | (intros; apply GlobalTheory.InertiaEigenvalues.lifting_along_exact_triple <;> assumption)
end _root_.GlobalTheory.T
