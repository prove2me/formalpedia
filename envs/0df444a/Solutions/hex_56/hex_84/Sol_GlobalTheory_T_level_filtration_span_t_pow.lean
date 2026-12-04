-- Prove2me | solution 1 for GlobalTheory.T.level_filtration_span_t_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:00:28.222249+00:00
-- url     : https://prove2.me/submissions/117432a7-50f9-4462-bfc4-d5ab5adb1c9f

import Mathlib
import Definitions.hex_bf.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFiltrationSpanTPow
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_65.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFiltrationSpanTPowStatement
import Theorems.hex_95.hex_11.Thm_GlobalTheory_CompanionTheory_LatPdpB_dividedPowerFiltration_lev_eq_span_pow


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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ (r : ℕ) (t : (per l K).P), (t : (per l K).B) = (per l K).tB → pdP (lev h k).γB r = Ideal.span {(lev h k).toB t ^ r} := by
  first | exact @GlobalTheory.CompanionTheory.LatPdpB.dividedPowerFiltration_lev_eq_span_pow | exact GlobalTheory.CompanionTheory.LatPdpB.dividedPowerFiltration_lev_eq_span_pow | (intros; apply GlobalTheory.CompanionTheory.LatPdpB.dividedPowerFiltration_lev_eq_span_pow <;> assumption)
end _root_.GlobalTheory.T
