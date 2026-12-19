-- Prove2me | solution 1 for MixedPB.equal_split_ne_value_based_after_standard_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:04:52.800592+00:00
-- url     : https://prove2.me/submissions/12c6ec74-92ed-4d56-b7ca-5de06b821a6d

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB.ESneVBLemma
open MixedPB

def inst : Instance 2 (Fin 2) where
  budget := 20
  approvals := ![{0, 1}, {0}]
  cost := ![10, 1]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma s0 : supporters inst 0 = {0, 1} := by simp only [supporters, inst]; decide
lemma s1 : supporters inst 1 = {0} := by simp only [supporters, inst]; decide
lemma c0 : inst.cost 0 = 10 := rfl
lemma c1 : inst.cost 1 = 1 := rfl
lemma v0 : projectValue inst inst.cost 0 = 2 := by
  simp only [projectValue, s0, c0]; norm_num
lemma v1 : projectValue inst inst.cost 1 = 1 := by
  simp only [projectValue, s1, c1]; norm_num
lemma fin2 (p : Fin 2) : p = 0 ∨ p = 1 := by fin_cases p <;> simp

end MixedPB.ESneVBLemma

open MixedPB MixedPB.ESneVBLemma in
theorem solution :
    ∃ (I : Instance 2 (Fin 2)) (B_G B_MES : ℝ) (P₀ : Finset (Fin 2)) (vstar : ℝ),
      IsGreedyOutcome I .standard B_G ∅ P₀ ∧
      IsThresholdValue I I.cost B_MES P₀ vstar ∧
      valueBasedPayment I I.cost P₀ vstar ≠ equalSplitPayment I P₀ := by
  refine ⟨inst, 1, 20, {1}, 2, ?_, ?_, ?_⟩
  · -- standard Greedy with budget 1 skips the unaffordable project 0 and picks project 1
    unfold IsGreedyOutcome
    refine GreedyRun.step_standard ∅ {1} 1 rfl ⟨⟨by simp, by simp [costSet, c1]⟩, ?_⟩ ?_
    · rintro q ⟨_, hq⟩
      rcases fin2 q with rfl | rfl
      · simp [costSet, c0] at hq
      · exact le_rfl
    · refine GreedyRun.stop _ ?_
      intro r hr
      rcases fin2 r with rfl | rfl
      · simp [costSet, c0, c1]
      · simp at hr
  · right
    refine ⟨⟨0, ⟨by decide, ?_⟩, v0⟩, ?_⟩
    · have : upperContour inst inst.cost {1} 0 = ∅ := by
        ext r
        simp only [upperContour, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl; rw [v0, v1]; norm_num
      rw [this]; simp [costSet, c0]; norm_num
    · rintro q ⟨hq, _⟩
      rcases fin2 q with rfl | rfl
      · rw [v0]
      · simp at hq
  · intro h
    have h0 := congrFun h 0
    have hint : ({1} : Finset (Fin 2)) ∩ inst.approvals 0 = {1} := by
      simp only [inst]; decide
    simp only [valueBasedPayment, equalSplitPayment, hint, Finset.sum_singleton, v1, s1, c1]
      at h0
    norm_num at h0
