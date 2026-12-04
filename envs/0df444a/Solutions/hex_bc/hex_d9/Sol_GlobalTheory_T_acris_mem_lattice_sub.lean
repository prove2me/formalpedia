-- Prove2me | solution 1 for GlobalTheory.T.acris_mem_lattice_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:51:42.377744+00:00
-- url     : https://prove2.me/submissions/0a9c94d0-9349-4797-8db2-5c8eecebea07

import Mathlib
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_40.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSubStatement
import Theorems.hex_70.hex_c0.Thm_GlobalTheory_CompanionTheory_LatCris_cris_in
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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (M k : ℕ) (c : Acris l), Lat.pk l k (ACris.iota ℂ_[l] l c) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by
  first | exact @GlobalTheory.CompanionTheory.LatCris.cris_in | exact GlobalTheory.CompanionTheory.LatCris.cris_in | (intros; apply GlobalTheory.CompanionTheory.LatCris.cris_in <;> assumption)
end _root_.GlobalTheory.T
