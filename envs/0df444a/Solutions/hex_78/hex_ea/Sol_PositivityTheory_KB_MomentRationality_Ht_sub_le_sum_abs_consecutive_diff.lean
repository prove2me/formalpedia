-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.sub_le_sum_abs_consecutive_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:30.938723+00:00
-- url     : https://prove2.me/submissions/eb3a07b9-a6dd-4680-beb3-5d6211a13b7d

import Mathlib
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
namespace PositivityTheory.KB.MomentRationality.Ht
theorem _root_.solution {N : ℕ} (s : Fin N → ℝ) (i j : Fin N) :
    s i - s j ≤ ∑ a : Fin N, ∑ b : Fin N, if (b : ℕ) = a + 1 then |s a - s b| else 0 := by
  classical
  set f : ℕ → ℝ := fun k => if h : k < N then s ⟨k, h⟩ else 0 with hf
  have hfs : ∀ a : Fin N, f a = s a := fun a => by simp [hf, a.2]
  have hW : (∑ a : Fin N, ∑ b : Fin N, if (b : ℕ) = a + 1 then |s a - s b| else 0) =
      ∑ k ∈ Finset.range N, if k + 1 < N then |f k - f (k + 1)| else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if k + 1 < N then |f k - f (k + 1)| else 0)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a : ℕ) + 1 < N
    · rw [Finset.sum_eq_single ⟨(a : ℕ) + 1, ha⟩]
      · simp [ha, hf, a.2]
      · intro b _ hb
        rw [if_neg]
        intro e
        exact hb (Fin.ext e)
      · simp
    · rw [if_neg ha]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      intro e
      exact ha (e ▸ b.2)
  rw [hW, ← hfs i, ← hfs j]
  have key : ∀ a b : ℕ, a ≤ b → b < N → |f a - f b| ≤
      ∑ k ∈ Finset.range N, if k + 1 < N then |f k - f (k + 1)| else 0 := by
    intro a b hab hb
    have htel : f a - f b = ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have := Finset.sum_range_sub' (fun k => f (a + k)) (b - a)
      simp only [add_zero] at this
      rw [show a + (b - a) = b by omega] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => by rw [add_assoc]
    rw [htel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : Finset.Ico a b ⊆ Finset.range N := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_range]
      omega
    refine (Finset.sum_le_sum fun k hk => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by split_ifs <;> simp)
    · simp only [Finset.mem_Ico] at hk
      rw [if_pos (by omega)]
  rcases le_total (i : ℕ) j with h | h
  · exact (le_abs_self _).trans (key i j h j.2)
  · refine le_trans ?_ (key j i h i.2)
    rw [abs_sub_comm]
    exact le_abs_self _
end PositivityTheory.KB.MomentRationality.Ht
