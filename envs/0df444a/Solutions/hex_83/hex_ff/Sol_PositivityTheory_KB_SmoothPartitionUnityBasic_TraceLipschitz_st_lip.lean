-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.st_lip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:29:45.583571+00:00
-- url     : https://prove2.me/submissions/3e768df0-acea-4f13-8c36-de5119477291

import Mathlib
import Definitions.hex_f5.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DotVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
theorem _root_.solution : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ,
    |Real.smoothTransition a - Real.smoothTransition b| ≤ K * |a - b| := by
  obtain ⟨K, hK⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    (s := Set.Icc (0 : ℝ) 1) (by simp) (convex_Icc 0 1) isCompact_Icc
  refine ⟨K, K.2, fun a b => ?_⟩
  have hp : ∀ x : ℝ, Real.smoothTransition (max 0 (min x 1)) = Real.smoothTransition x := by
    intro x
    by_cases h0 : x ≤ 0
    · rw [show max 0 (min x 1) = (0 : ℝ) by rw [min_eq_left (by linarith), max_eq_left h0],
        Real.smoothTransition.zero_of_nonpos le_rfl, Real.smoothTransition.zero_of_nonpos h0]
    by_cases h1 : 1 ≤ x
    · rw [show max 0 (min x 1) = (1 : ℝ) by rw [min_eq_right h1, max_eq_right zero_le_one],
        Real.smoothTransition.one_of_one_le le_rfl, Real.smoothTransition.one_of_one_le h1]
    · push Not at h0 h1
      rw [min_eq_left h1.le, max_eq_right h0.le]
  have hm : ∀ x : ℝ, max 0 (min x 1) ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  rw [← hp a, ← hp b]
  have h1 := hK.dist_le_mul _ (hm a) _ (hm b)
  rw [Real.dist_eq, Real.dist_eq] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  calc |max 0 (min a 1) - max 0 (min b 1)| ≤ |min a 1 - min b 1| := by
        rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    _ ≤ |a - b| := by
        have := abs_min_sub_min_le_max a 1 b 1
        simpa using this
end PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
