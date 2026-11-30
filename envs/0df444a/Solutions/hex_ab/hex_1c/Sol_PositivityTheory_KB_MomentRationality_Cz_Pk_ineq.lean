-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.ineq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:58:18.962208+00:00
-- url     : https://prove2.me/submissions/47311df0-4464-4e6f-a3be-c9950db78e76

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_44.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_AbsLeA
import Theorems.hex_52.hex_e0.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_ineqN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (hN : 2 ≤ N) (T B : ℝ) (hB : B < 2 * ((N : ℝ) - 1)) : ∃ c ε : ℝ, 0 < ε ∧
    ∀ s : Fin N → ℝ, ∑ i, s i = 0 → Cone T s → B * W s - 2 * Phi s ≤ c - ε * ∑ i, |s i| := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hB' : B < 2 * (n : ℝ) := by push_cast at hB; linarith
  obtain ⟨c, ε, hε, hc⟩ := ineqN n hn T B hB'
  refine ⟨c, ε, hε, ?_⟩
  intro s hs hC
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ i : Fin (n + 1), s i = t i :=
    ⟨fun k => if h : k < n + 1 then s ⟨k, h⟩ else 0, fun i => by simp [i.isLt]⟩
  unfold Cone at hC
  unfold W Phi
  have hchain : ∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + T := by
    intro k hk
    have h1 := hC ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl
    rw [ht, ht] at h1
    simpa using h1
  simp only [ht] at hs ⊢
  have hs' : ∑ k ∈ range (n + 1), t k = 0 := by
    rw [Finset.sum_range]
    exact hs
  have e1 : ∑ i : Fin (n + 1), |t i| = ∑ k ∈ range (n + 1), |t k| :=
    (Finset.sum_range fun k => |t k|).symm
  have e2 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if (j : ℕ) = (i : ℕ) + 1 then |t i - t j| else 0) = ∑ k ∈ range n, |t k - t (k + 1)| := by
    calc (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if (j : ℕ) = (i : ℕ) + 1 then |t i - t j| else 0)
        = ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), if b = a + 1 then |t a - t b| else 0 := by
          rw [Finset.sum_range]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.sum_range]
      _ = ∑ a ∈ range (n + 1), if a < n then |t a - t (a + 1)| else 0 := by
          refine sum_congr rfl fun a _ => ?_
          rw [Finset.sum_ite_eq']
          simp
      _ = ∑ k ∈ range n, |t k - t (k + 1)| := by
          rw [Finset.sum_range_succ, if_neg (lt_irrefl n), add_zero]
          exact sum_congr rfl fun a ha => if_pos (mem_range.mp ha)
  have e3 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i < j then t i - t j else 0) =
      ∑ j ∈ range (n + 1), ∑ i ∈ range j, (t i - t j) := by
    calc (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i < j then t i - t j else 0)
        = ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), if a < b then t a - t b else 0 := by
          rw [Finset.sum_range]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.sum_range]
          exact sum_congr rfl fun j _ => if_congr Fin.lt_iff_val_lt_val rfl rfl
      _ = ∑ b ∈ range (n + 1), ∑ a ∈ range (n + 1), if a < b then t a - t b else 0 := sum_comm
      _ = ∑ j ∈ range (n + 1), ∑ i ∈ range j, (t i - t j) := by
          refine sum_congr rfl fun b hb => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext a
          simp only [mem_filter, mem_range] at hb ⊢
          omega
  rw [e1, e2, e3]
  exact hc t hchain hs'
end PositivityTheory.KB.MomentRationality.Cz.Pk
