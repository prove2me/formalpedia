-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_pad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:24.092136+00:00
-- url     : https://prove2.me/submissions/a6135548-876c-4429-b5ff-4e56bc339b11

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_c8.hex_2f.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_pos
import Theorems.hex_ca.hex_40.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_neg
import Theorems.hex_98.hex_5e.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_mat_padL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants.AlternatingWeights
theorem _root_.solution {n M q : ℕ} (hnm : n ≤ M) (σ : Equiv.Perm (Fin q)) (w : Fin q → InfinitePlace L)
    (Y : Fin q → HS L n) : tmC (N := M) σ w (fun i => padL n M (Y i)) = tmC σ w Y := by
  by_cases hw : ∀ i, w (σ i) = w i
  · rw [tmC_pos hw, tmC_pos hw]
    simp only [mat_padL]
    refine (Fintype.sum_of_injective (fun b : Fin q → Fin n => fun i => Fin.castLE hnm (b i)) ?_ _ _ ?_ ?_).symm
    · intro b b' hb
      funext i
      have := congrFun hb i
      exact Fin.castLE_injective hnm this
    · intro a ha
      have : ∃ i, ¬ ((a i : ℕ) < n) := by
        by_contra hc
        push Not at hc
        exact ha ⟨fun i => ⟨a i, hc i⟩, funext fun i => Fin.ext rfl⟩
      obtain ⟨i, hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [padM, hi])
    · intro b
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [padM]
  · rw [tmC_neg hw, tmC_neg hw]
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
