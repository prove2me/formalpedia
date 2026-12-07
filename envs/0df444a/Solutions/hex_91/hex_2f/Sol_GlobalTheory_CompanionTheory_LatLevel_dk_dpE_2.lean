-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LatLevel.dk_dpE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:58:57.115486+00:00
-- url     : https://prove2.me/submissions/0af63f75-ca10-4c4d-9d4b-321c1f26c02c

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_26.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSubReductionMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatLevel
theorem solution (l : ℕ) [Fact l.Prime] (M k i : ℕ) :
    Lat.dk l k (Lat.dpE (Lat.fk l (k + 1)) (xi0 l) l M i) = Lat.dpE (Lat.fk l k) (xi0 l) l M i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
