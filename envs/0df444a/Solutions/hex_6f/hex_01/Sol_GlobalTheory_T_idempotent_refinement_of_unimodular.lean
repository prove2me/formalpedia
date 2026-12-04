-- Prove2me | solution 1 for GlobalTheory.T.idempotent_refinement_of_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:50:06.053625+00:00
-- url     : https://prove2.me/submissions/04a64dce-4c9c-4b04-a6b4-9ce73b73a0b1

import Mathlib
import Definitions.hex_00.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentRefinementOfUnimodular
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_58.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentRefinementOfUnimodularStatement
import Theorems.hex_12.hex_0e.Thm_GlobalTheory_CompanionTheory_TestCover_test_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l), A.IsTest → ∀ {m : ℕ} (s : Fin m → A.U), Ideal.span (Set.range s) = ⊤ → ∃ e : Fin m → A.A, (∀ k, IsIdempotentElem (e k)) ∧ Ideal.span (Set.range e) = ⊤ ∧ ∀ k, A.sharp (e k) ∈ Ideal.span {s k} := by
  first | exact @GlobalTheory.CompanionTheory.TestCover.test_cover | exact GlobalTheory.CompanionTheory.TestCover.test_cover | (intros; apply GlobalTheory.CompanionTheory.TestCover.test_cover <;> assumption)
end _root_.GlobalTheory.T
