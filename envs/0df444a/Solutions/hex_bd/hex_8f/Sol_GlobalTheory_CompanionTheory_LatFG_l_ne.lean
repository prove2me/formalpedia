-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatFG.l_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:57:29.283419+00:00
-- url     : https://prove2.me/submissions/50c1d949-8b3a-44eb-ab29-7a92f72c7c53

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_01.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSumStatement
import Definitions.hex_56.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPowStatement
import Definitions.hex_49.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationFg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatFG
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
variable {f ξ l}
namespace GlobalTheory.CompanionTheory.LatFG
theorem _root_.solution {m : ℕ} (h : Lat.Hyp f ξ l m) : l ≠ 0 := by
  rintro rfl
  exact h.l0 (by simp)
end GlobalTheory.CompanionTheory.LatFG
