-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LatC.dk_fk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:21:55.004662+00:00
-- url     : https://prove2.me/submissions/67b07343-a7f5-48b7-b3c3-0a036fd8dc72

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_50.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphism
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
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatC
variable {l : ℕ} [Fact l.Prime]
theorem solution (k : ℕ) (w : Ainf l) : dk l k (fk l (k + 1) w) = fk l k w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | (ext; simp) | simp | simp_all | ring | omega | tauto
