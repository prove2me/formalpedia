-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.S_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:59:49.860127+00:00
-- url     : https://prove2.me/submissions/cd8f097a-9ba1-4c43-aa2c-f698e5efac6f

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_CompanionTheory_LatCpl_S_le_span
import Theorems.hex_85.hex_05.Thm_GlobalTheory_CompanionTheory_LatCpl_head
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
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {m : ℕ} (h : Hyp f ξ l m) {i : ℕ} (hi : i < m) {x : B} (hx : x ∈ S f ξ l M i)
    (hx' : x ∈ Ideal.span {f ξ ^ (i + 1)}) : x ∈ S f ξ l M (i + 1) := by
  obtain ⟨w, hw⟩ := head f ξ l M i hx
  have h1 : f w * dpE f ξ l M i ∈ Ideal.span {f ξ ^ (i + 1)} := by
    have := Ideal.sub_mem _ hx' (S_le_span f ξ l M (i + 1) hw)
    rwa [sub_sub_cancel] at this
  obtain ⟨d, rfl⟩ := dvd_of_mem M h hi h1
  have h2 : f (ξ * d) * dpE f ξ l M i ∈ S f ξ l M (i + 1) := by
    refine AddSubgroup.subset_closure ⟨d * ((l ^ M * (i + 1) : ℕ) : W), i + 1, le_rfl, ?_⟩
    rw [map_mul, map_mul, map_natCast, mul_comm (f ξ), mul_assoc, xi_mul M h, mul_assoc]
  have := AddSubgroup.add_mem _ hw h2
  rwa [sub_add_cancel] at this
end GlobalTheory.CompanionTheory.LatCpl
