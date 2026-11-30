-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatIdeal.mem_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:03:59.598621+00:00
-- url     : https://prove2.me/submissions/0055dd17-473a-4770-a442-773f8ee5e8f8

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_01.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSumStatement
import Definitions.hex_2d.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeXiMulDpowSuccStatement
import Definitions.hex_85.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeIdealIffSum
import Theorems.hex_d4.hex_0b.Thm_GlobalTheory_CompanionTheory_LatIdeal_mem_I_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatIdeal
namespace GlobalTheory.CompanionTheory.LatIdeal
theorem _root_.solution : ∀ {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ) (m : ℕ),
    Lat.Hyp f ξ l m → ∀ x : Lat.A f ξ l M, x ∈ Lat.I f ξ l M ↔
      ∃ (n : ℕ) (c : Fin n → W), Lat.ι f ξ l M x = ∑ i, f (c i) * Lat.dpE f ξ l M (i + 1) := by
  intro W B _ _ _ f ξ l M m H x
  exact mem_I_iff f ξ l M m H x
end GlobalTheory.CompanionTheory.LatIdeal
