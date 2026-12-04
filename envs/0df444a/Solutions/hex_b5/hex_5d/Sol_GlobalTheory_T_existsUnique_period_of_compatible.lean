-- Prove2me | solution 1 for GlobalTheory.T.existsUnique_period_of_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:03:55.52502+00:00
-- url     : https://prove2.me/submissions/6502f2e6-a74c-45f8-a03b-38f50b082b64

import Mathlib
import Definitions.hex_a5.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniquePeriodOfCompatible
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_24.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniquePeriodOfCompatibleStatement
import Theorems.hex_b0.hex_a4.Thm_GlobalTheory_CompanionTheory_LatC_levSys_existsUnique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M), ∀ y : ∀ m, ((levSys h).L m).B, (∀ m, (levSys h).dB m (y (m + 1)) = y m) → ∃! x : (per l K).P, ∀ m, ((levSys h).L m).toB x = y m := by
  first | exact @GlobalTheory.CompanionTheory.LatC.levSys_existsUnique | exact GlobalTheory.CompanionTheory.LatC.levSys_existsUnique | (intros; apply GlobalTheory.CompanionTheory.LatC.levSys_existsUnique <;> assumption)
end _root_.GlobalTheory.T
