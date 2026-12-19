-- Prove2me | solution 1 for MixedPB.value_greedy_cardinality_satisfaction_equal_costs_is_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:12:12.269002+00:00
-- url     : https://prove2.me/submissions/b393dbdd-f62c-4e99-a006-3b537002a5e9

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace VGCard

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma value_le_iff (I : Instance n P) (c : ℝ) (hc : ∀ p, I.cost p = c) (p q : P) :
    projectValue I (fun _ => (1 : ℝ)) q ≤ projectValue I (fun _ => (1 : ℝ)) p ↔
      (supporters I q).card ≤ (supporters I p).card := by
  have hcpos : 0 < c := hc p ▸ I.cost_pos p
  unfold projectValue
  rw [hc p, hc q, mul_one, mul_one, div_le_div_iff_of_pos_right hcpos]
  exact Nat.cast_le

end VGCard

open VGCard in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (c : ℝ) (hc : ∀ p, I.cost p = c) (B : ℝ) (P₀ Pstar : Finset P) :
    IsValueGreedyOutcome I (fun _ => 1) B P₀ Pstar ↔ IsGreedyOutcome I .standard B P₀ Pstar := by
  unfold IsValueGreedyOutcome IsGreedyOutcome
  constructor
  · intro h
    induction h with
    | stop S hstop => exact GreedyRun.stop S hstop
    | step S T p haff hmax _ ih =>
        exact GreedyRun.step_standard S T p rfl
          ⟨haff, fun q hq => (value_le_iff I c hc p q).1 (hmax q hq)⟩ ih
  · intro h
    induction h with
    | stop S hstop => exact ValueGreedyRun.stop S hstop
    | stop_early _ _ hv _ _ => cases hv
    | step_early _ _ _ hv _ _ _ _ => cases hv
    | step_standard S T p _ hmax _ ih =>
        exact ValueGreedyRun.step S T p hmax.1
          (fun q hq => (value_le_iff I c hc p q).2 (hmax.2 q hq)) ih
