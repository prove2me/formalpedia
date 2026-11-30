-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.gA_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:59:50.449723+00:00
-- url     : https://prove2.me/submissions/5b7ec64f-e2e4-45bd-85a9-653c0ad45743

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_22.hex_e4.Thm_GlobalTheory_CompanionTheory_LatCpl_dvd_of_mem
import Theorems.hex_b3.hex_b6.Thm_GlobalTheory_CompanionTheory_LatCpl_xi_mul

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
variable (f ξ l)
variable {f ξ l}
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {m : ℕ} (h : Hyp f ξ l m) {i : ℕ} (hi : i < m) (w : W) :
    gA f ξ l M i w ∈ F f ξ l M (i + 1) ↔ ξ ∣ w := by
  rw [mem_F, ι_gA]
  constructor
  · exact dvd_of_mem M h hi
  · rintro ⟨d, rfl⟩
    rw [map_mul, mul_comm (f ξ), mul_assoc, xi_mul M h]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (dpE_mem f ξ l M (i + 1)))
end GlobalTheory.CompanionTheory.LatCpl
