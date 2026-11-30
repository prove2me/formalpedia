-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.co_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:09.774631+00:00
-- url     : https://prove2.me/submissions/79bf9f7d-b145-4af3-ba2a-4285a8e9646e

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete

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
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {l : ℕ} (hl : l ≠ 0) (M i : ℕ) :
    (((l ^ M * (i + 1) : ℕ) : ℚ)) * co l M (i + 1) = co l M i := by
  have h1 : (l : ℚ) ≠ 0 := by exact_mod_cast hl
  have h2 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h3 : ((i : ℚ) + 1) ≠ 0 := by positivity
  have hL : (l : ℚ) ^ M ≠ 0 := pow_ne_zero _ h1
  simp only [co, Nat.factorial_succ]
  push_cast
  generalize (l : ℚ) ^ M = L at hL
  field_simp
  rw [pow_succ, mul_comm, mul_assoc, one_div, inv_mul_cancel₀ hL, mul_one]
end GlobalTheory.CompanionTheory.LatCpl
