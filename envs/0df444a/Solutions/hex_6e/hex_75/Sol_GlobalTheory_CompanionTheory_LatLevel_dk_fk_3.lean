-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.LatLevel.dk_fk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:43:32.532328+00:00
-- url     : https://prove2.me/submissions/34f550e9-b121-4396-9a4d-c6caa5ed8ab3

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
theorem solution (l : ℕ) [Fact l.Prime] (k : ℕ) (w : Ainf l) :
    Lat.dk l k (Lat.fk l (k + 1) w) = Lat.fk l k w := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Lat.dk; try unfold Lat.fk; first | rfl | omega | ring | norm_num | simp_all | grind)
