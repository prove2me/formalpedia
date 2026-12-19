-- Prove2me | solution 1 for ChoresWMMS.observation_1_direct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:52:05.011859+00:00
-- url     : https://prove2.me/submissions/b96476a4-97c0-48ca-82e1-d28cfb5f242c

import Theorems.hex_f0.hex_5f.Thm_ChoresWMMS_lemma_2

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace O1D

open Finset T4

theorem weight_pos (k i : ℕ) : 0 < weight k i := by
  unfold weight; split_ifs <;> positivity

theorem cost_nonneg (k j : ℕ) (x : T4Item k) : 0 ≤ cost k j x := by
  have hw := fun i => (weight_pos k i).le
  rcases x with u | ⟨g, p | q⟩
  · simp only [cost]; split_ifs <;> linarith [hw j]
  · simp only [cost]; split_ifs <;> linarith [hw j, hw (g.val + 2)]
  · simp only [cost]; split_ifs <;> linarith [hw j, hw (g.val + 2)]

theorem inB_mono {k : ℕ} (i j : ℕ) (hij : i ≤ j) (x : T4Item k) (hx : inB i x = true) :
    inB j x = true := by
  rcases x with u | ⟨g, p | q⟩
  · simp only [inB, decide_eq_true_eq] at hx ⊢; omega
  · simp only [inB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    rcases hx with h | ⟨h1, h2⟩
    · left; omega
    · rcases Nat.lt_or_ge i j with h | h
      · left; omega
      · right; obtain rfl : i = j := by omega
        exact ⟨h1, h2⟩
  · simp only [inB, decide_eq_true_eq] at hx ⊢; omega

theorem cost_inB (k j : ℕ) (hj : 2 ≤ j) (x : T4Item k) (hx : inB j x = true) :
    cost k j x = 2 * weight k j := by
  rcases x with u | ⟨g, p | q⟩
  · simp [cost, show j ≠ 1 by omega]
  · simp only [inB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with h | ⟨h1, h2⟩
    · simp [cost, h]
    · simp [cost, h1, h2]
  · simp only [inB, decide_eq_true_eq] at hx
    simp [cost, hx]

end O1D
end ChoresWMMS

open ChoresWMMS ChoresWMMS.O1D Finset in
theorem solution (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k]
    (hk : 4 / ϵ ^ 2 < k) (A : T4Item k → T4Agent k) (β : ℝ) (hβ : β < 2)
    (hA : IsApproxWMMS (thm4Instance k) β A) (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k - 1)
    (x : T4Item k) (hx : T4.inB (i + 1) x = true) :
    T4.agentGroup (A x) ≤ i := by
  by_contra hc
  push Not at hc
  set a := A x with ha
  set j := T4.agentGroup a with hj
  have hjB : T4.inB j x = true := inB_mono (i + 1) j (by omega) x hx
  have hv : (thm4Instance k).v a x = 2 * (thm4Instance k).w a := by
    simp only [thm4Instance]
    rw [← hj]; exact cost_inB k j (by omega) x hjB
  have hwpos : 0 < (thm4Instance k).w a := by simp only [thm4Instance]; exact weight_pos k _
  have hcost : (thm4Instance k).v a x ≤ (thm4Instance k).cost a (bundle A a) := by
    unfold Instance.cost
    apply single_le_sum (f := fun e => (thm4Instance k).v a e)
    · intro e _; simp only [thm4Instance]; exact cost_nonneg k _ e
    · simp [bundle, ha]
  have hb := hA a
  rw [lemma_2 ϵ hϵ0 hϵ1 k hk a] at hb
  nlinarith
