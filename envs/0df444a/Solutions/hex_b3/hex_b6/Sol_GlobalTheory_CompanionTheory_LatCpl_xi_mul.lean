-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.xi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:41.312899+00:00
-- url     : https://prove2.me/submissions/8e40f68e-2456-4672-8a79-6a0a062c4ddf

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_88.hex_c6.Thm_GlobalTheory_CompanionTheory_LatCpl_co_succ
import Theorems.hex_49.hex_06.Thm_GlobalTheory_CompanionTheory_LatCpl_l_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
open CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
variable {f ξ l}
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {m : ℕ} (h : Hyp f ξ l m) (i : ℕ) :
    f ξ * dpE f ξ l M i = ((l ^ M * (i + 1) : ℕ) : B) * dpE f ξ l M (i + 1) := by
  rw [dpE_eq, dpE_eq, mul_smul_comm, ← pow_succ', ← co_succ (l_ne h) M i, mul_smul,
    Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul]
end GlobalTheory.CompanionTheory.LatCpl
