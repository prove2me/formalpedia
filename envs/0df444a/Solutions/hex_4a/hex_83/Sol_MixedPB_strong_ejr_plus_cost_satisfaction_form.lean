-- Prove2me | solution 1 for MixedPB.strong_ejr_plus_cost_satisfaction_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:16:28.184377+00:00
-- url     : https://prove2.me/submissions/fdf108ce-91d2-41bd-bdf0-9f54c94d91d1

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB.SEJRCostLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma term_eq (I : Instance n P) (G : GeneralSatisfaction I) (hG : G.μ = I.cost)
    (N' : Finset (Fin n)) (p q : P) :
    strongEJRTerm I G N' p q =
      min (I.cost q / ((N' ∩ supporters I q).card : ℝ))
        (I.cost q / ((N' ∩ supporters I p).card : ℝ)) := by
  unfold strongEJRTerm
  rw [hG]
  have hq := (I.cost_pos q).ne'
  have hp := (I.cost_pos p).ne'
  have e1 : I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q) =
      1 / ((N' ∩ supporters I q).card : ℝ) := by
    rw [mul_comm, ← div_div, div_self hq]
  have e2 : I.cost p / (((N' ∩ supporters I p).card : ℝ) * I.cost p) =
      1 / ((N' ∩ supporters I p).card : ℝ) := by
    rw [mul_comm, ← div_div, div_self hp]
  rw [e1, e2, mul_min_of_nonneg _ _ (I.cost_pos q).le, mul_one_div, mul_one_div]

end MixedPB.SEJRCostLemma

open MixedPB MixedPB.SEJRCostLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I) (hG : G.μ = I.cost) (α : ℝ)
    (Pstar : Finset P) :
    StrongEJRPlus I G α Pstar ↔
      ∀ p ∉ Pstar, ∀ N' : Finset (Fin n), (N' ∩ supporters I p).Nonempty →
        ∃ i ∈ N', α * I.budget / (n : ℝ) <
          ∑ q ∈ (insert p Pstar) ∩ I.approvals i,
            min (I.cost q / ((N' ∩ supporters I q).card : ℝ))
              (I.cost q / ((N' ∩ supporters I p).card : ℝ)) := by
  unfold StrongEJRPlus
  simp only [term_eq I G hG]
