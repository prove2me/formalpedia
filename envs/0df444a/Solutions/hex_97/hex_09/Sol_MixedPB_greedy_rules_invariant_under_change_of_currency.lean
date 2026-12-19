-- Prove2me | solution 1 for MixedPB.greedy_rules_invariant_under_change_of_currency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:42:02.657491+00:00
-- url     : https://prove2.me/submissions/6d19f6f6-43eb-4316-bacd-0ba0f1541c1e

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

open MixedPB

namespace Currency

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section
variable (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
  (hcost : ∀ p, I'.cost p = s * I.cost p)
include hs happ hcost

lemma supp (p : P) : supporters I' p = supporters I p := by
  unfold supporters; rw [happ]

lemma cs (S : Finset P) : costSet I' S = s * costSet I S := by
  unfold costSet; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hcost p

lemma aff (B : ℝ) (S : Finset P) (p : P) :
    AffordableAt I' (s * B) S p ↔ AffordableAt I B S p := by
  unfold AffordableAt
  rw [cs I I' s hs happ hcost, hcost, ← mul_add, mul_le_mul_iff_of_pos_left hs]

lemma exh (B : ℝ) (S : Finset P) : ExhaustiveAt I' (s * B) S ↔ ExhaustiveAt I B S := by
  unfold ExhaustiveAt
  simp only [cs I I' s hs happ hcost, hcost, ← mul_add, mul_lt_mul_iff_of_pos_left hs]

lemma greedy_fwd (B : ℝ) (v : GreedyVariant) (S T : Finset P) (h : GreedyRun I B v S T) :
    GreedyRun I' (s * B) v S T := by
  induction h with
  | stop S hstop => exact GreedyRun.stop S ((exh I I' s hs happ hcost B S).2 hstop)
  | stop_early S p hv hmax hun =>
      refine GreedyRun.stop_early S p hv ?_ ?_
      · unfold MaxSupportUnselected at hmax ⊢; simpa [supp I I' s hs happ hcost] using hmax
      · rw [cs I I' s hs happ hcost, hcost, ← mul_add]; exact mul_lt_mul_of_pos_left hun hs
  | step_standard S T p hv hmax _ ih =>
      refine GreedyRun.step_standard S T p hv ⟨(aff I I' s hs happ hcost B S p).2 hmax.1,
        fun q hq => ?_⟩ ih
      rw [supp I I' s hs happ hcost, supp I I' s hs happ hcost]
      exact hmax.2 q ((aff I I' s hs happ hcost B S q).1 hq)
  | step_early S T p hv hmax hle _ ih =>
      refine GreedyRun.step_early S T p hv ?_ ?_ ih
      · unfold MaxSupportUnselected at hmax ⊢; simpa [supp I I' s hs happ hcost] using hmax
      · rw [cs I I' s hs happ hcost, hcost, ← mul_add]; exact mul_le_mul_of_nonneg_left hle hs.le

lemma score (S : Finset P) (p : P) : greedyCCScore I' S p = greedyCCScore I S p / s := by
  unfold greedyCCScore
  rw [supp I I' s hs happ hcost, hcost, happ, div_div, mul_comm s]

lemma cc_fwd (B : ℝ) (S T : Finset P) (h : GreedyCCRun I B S T) :
    GreedyCCRun I' (s * B) S T := by
  induction h with
  | stop S hstop =>
      refine GreedyCCRun.stop S ?_
      rw [exh I I' s hs happ hcost, happ]; exact hstop
  | step S T p hunrep haff hmax _ ih =>
      refine GreedyCCRun.step S T p (by rw [happ]; exact hunrep)
        ((aff I I' s hs happ hcost B S p).2 haff) (fun q hq => ?_) ih
      rw [score I I' s hs happ hcost, score I I' s hs happ hcost]
      exact div_le_div_of_nonneg_right (hmax q ((aff I I' s hs happ hcost B S q).1 hq)) hs.le

lemma pv (μ : P → ℝ) (p : P) : projectValue I' μ p = projectValue I μ p / s := by
  unfold projectValue
  rw [supp I I' s hs happ hcost, hcost, div_div, mul_comm s]

lemma vg_fwd (μ : P → ℝ) (B : ℝ) (S T : Finset P) (h : ValueGreedyRun I μ B S T) :
    ValueGreedyRun I' μ (s * B) S T := by
  induction h with
  | stop S hstop => exact ValueGreedyRun.stop S ((exh I I' s hs happ hcost B S).2 hstop)
  | step S T p haff hmax _ ih =>
      refine ValueGreedyRun.step S T p ((aff I I' s hs happ hcost B S p).2 haff)
        (fun q hq => ?_) ih
      rw [pv I I' s hs happ hcost, pv I I' s hs happ hcost]
      exact div_le_div_of_nonneg_right (hmax q ((aff I I' s hs happ hcost B S q).1 hq)) hs.le

end

end Currency

open Currency in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (B : ℝ) (P₀ T : Finset P) :
    (∀ v : GreedyVariant,
      IsGreedyOutcome I' v (s * B) P₀ T ↔ IsGreedyOutcome I v B P₀ T) ∧
    (IsGreedyCCOutcome I' (s * B) P₀ T ↔ IsGreedyCCOutcome I B P₀ T) ∧
    (∀ μ : P → ℝ,
      IsValueGreedyOutcome I' μ (s * B) P₀ T ↔ IsValueGreedyOutcome I μ B P₀ T) := by
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have hcost' : ∀ p, I.cost p = s⁻¹ * I'.cost p := by
    intro p; rw [hcost]; field_simp
  have hB : s⁻¹ * (s * B) = B := by field_simp
  refine ⟨fun v => ⟨fun h => ?_, greedy_fwd I I' s hs happ hcost B v P₀ T⟩,
    ⟨fun h => ?_, cc_fwd I I' s hs happ hcost B P₀ T⟩,
    fun μ => ⟨fun h => ?_, vg_fwd I I' s hs happ hcost μ B P₀ T⟩⟩
  · have := greedy_fwd I' I s⁻¹ hs' happ.symm hcost' (s * B) v P₀ T h
    rwa [hB] at this
  · have := cc_fwd I' I s⁻¹ hs' happ.symm hcost' (s * B) P₀ T h
    rwa [hB] at this
  · have := vg_fwd I' I s⁻¹ hs' happ.symm hcost' μ (s * B) P₀ T h
    rwa [hB] at this
