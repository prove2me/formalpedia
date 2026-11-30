-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.head
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:49.539475+00:00
-- url     : https://prove2.me/submissions/e5f46b45-24e8-4404-804f-2be321a55405

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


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
theorem _root_.solution (i : ℕ) {y : B} (hy : y ∈ S f ξ l M i) :
    ∃ w : W, y - f w * dpE f ξ l M i ∈ S f ξ l M (i + 1) := by
  induction hy using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w, j, hj, rfl⟩ := hx
    rcases hj.eq_or_lt with rfl | hj
    · exact ⟨w, by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
    · exact ⟨0, by
        rw [map_zero, zero_mul, sub_zero]
        exact AddSubgroup.subset_closure ⟨w, j, hj, rfl⟩⟩
  | zero => exact ⟨0, by rw [map_zero, zero_mul, sub_zero]; exact AddSubgroup.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have := AddSubgroup.add_mem _ ha hb
    convert this using 1
    rw [map_add]; ring
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨-a, ?_⟩
    have := AddSubgroup.neg_mem _ ha
    convert this using 1
    rw [map_neg]; ring
end GlobalTheory.CompanionTheory.LatCpl
