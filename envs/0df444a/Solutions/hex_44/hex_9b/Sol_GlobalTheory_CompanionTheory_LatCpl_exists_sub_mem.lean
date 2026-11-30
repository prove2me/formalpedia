-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.exists_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:07:32.629459+00:00
-- url     : https://prove2.me/submissions/9c2d2d5c-ba6e-449f-b9d0-1a84ece5d5a3

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_CompanionTheory_LatCpl_S_le_span
import Theorems.hex_85.hex_05.Thm_GlobalTheory_CompanionTheory_LatCpl_head
import Theorems.hex_b2.hex_f5.Thm_GlobalTheory_CompanionTheory_LatCpl_mem_S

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
theorem _root_.solution {m : ℕ} (h : Hyp f ξ l m) {i : ℕ} (hi : i < m) {x : A f ξ l M}
    (hx : x ∈ F f ξ l M i) : ∃ w, x - gA f ξ l M i w ∈ F f ξ l M (i + 1) := by
  have h1 := mem_S M h hi.le x.2 hx
  obtain ⟨w, hw⟩ := head f ξ l M i h1
  refine ⟨w, ?_⟩
  rw [mem_F, map_sub, ι_gA]
  exact S_le_span f ξ l M (i + 1) hw
end GlobalTheory.CompanionTheory.LatCpl
