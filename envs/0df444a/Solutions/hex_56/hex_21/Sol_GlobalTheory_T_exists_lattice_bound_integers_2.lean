-- Prove2me | solution 2 for GlobalTheory.T.exists_lattice_bound_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:27:41.068477+00:00
-- url     : https://prove2.me/submissions/ee831ea5-0d35-4574-8141-140dc2311e62

import Mathlib
import Definitions.hex_d0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegers
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_2c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegersStatement
import Theorems.hex_ce.hex_5d.Thm_GlobalTheory_CompanionTheory_LatCOK_exists_uniform_mem_sub
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K], ∃ M : ℕ, ∀ (k : ℕ) (a : OK l K), Lat.pk l k (Lat.kP l K a) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by
  first | exact @GlobalTheory.CompanionTheory.LatCOK.exists_uniform_mem_sub | exact GlobalTheory.CompanionTheory.LatCOK.exists_uniform_mem_sub | (intros; apply GlobalTheory.CompanionTheory.LatCOK.exists_uniform_mem_sub <;> assumption)
end _root_.GlobalTheory.T
