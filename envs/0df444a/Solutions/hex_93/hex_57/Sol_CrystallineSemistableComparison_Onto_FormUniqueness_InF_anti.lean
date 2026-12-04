-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.InF.anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:05:39.479162+00:00
-- url     : https://prove2.me/submissions/59ce18d5-2568-4042-bdeb-2ed7bcb111fd

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
import Theorems.hex_ea.hex_26.Thm_GlobalTheory_LogCris_Thick_pdPow_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
variable {q V}
namespace CrystallineSemistableComparison.Onto.FormUniqueness
namespace InF
theorem _root_.solution {n r r' : ℕ} (h : r ≤ r') {x : Cn (modF (AF q V)) n} (hx : InF q V r' x) : InF q V r x :=
  fun s => Thick.pdPow_anti _ h (hx s)
end InF
end CrystallineSemistableComparison.Onto.FormUniqueness
