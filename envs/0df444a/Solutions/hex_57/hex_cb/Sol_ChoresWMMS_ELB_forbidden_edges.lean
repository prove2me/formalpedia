-- Prove2me | solution 1 for ChoresWMMS.ELB.forbidden_edges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:05:07.366548+00:00
-- url     : https://prove2.me/submissions/9f788ae6-b018-40b6-a582-074cc94d68b7

import Theorems.hex_6e.hex_7a.Thm_ChoresWMMS_ELB_wmms_bounds
import Theorems.hex_45.hex_34.Thm_ChoresWMMS_ELB_theorem_5_2

open Finset ChoresWMMS ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) (α : ℝ) (hα : α < q t)
    (A : Node K → Node K) (hA : IsApproxWMMS (inst t K) α A) (h : Node K)
    (hroot : ((A h).1 : ℕ) ≠ 0) : ((A h).1 : ℕ) < (h.1 : ℕ) := by
  have hV := (theorem_5_2 t ht K hK).2.1
  have hq : 0 < q t := by unfold q g; positivity
  set x := A h with hx
  by_contra hle
  push Not at hle
  have hW0 : 0 ≤ WMMS (inst t K) x := by
    unfold WMMS
    apply mul_nonneg (hV.1 x).le
    apply le_inf'
    intro B _
    apply le_trans _ (le_sup' (fun k => (inst t K).cost x (bundle B k) / (inst t K).w k) (mem_univ x))
    exact div_nonneg (sum_nonneg (fun e _ => hV.2 x e)) (hV.1 x).le
  have hWb := wmms_bounds t ht K x
  rw [if_neg hroot] at hWb
  -- cost of h for x
  have hc : (inst t K).v x h = 1 / 2 ^ (x.1 : ℕ) := by
    show cost x h = _
    unfold cost; rw [max_eq_left hle]
  have hmem : h ∈ bundle A x := by simp [bundle, hx]
  have hbund : (inst t K).v x h ≤ (inst t K).cost x (bundle A x) :=
    single_le_sum (f := fun e => (inst t K).v x e) (fun e _ => hV.2 x e) hmem
  have hAx := hA x
  have hp : (0:ℝ) < 2 ^ (x.1 : ℕ) := by positivity
  -- α * WMMS < 1/2^a
  have key : α * WMMS (inst t K) x < 1 / 2 ^ (x.1 : ℕ) := by
    rcases le_or_gt α 0 with h0 | h0
    · have : α * WMMS (inst t K) x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hW0
      have : (0:ℝ) < 1 / 2 ^ (x.1 : ℕ) := by positivity
      linarith
    · calc α * WMMS (inst t K) x ≤ α * (1 / (q t * 2 ^ (x.1 : ℕ))) :=
            mul_le_mul_of_nonneg_left hWb h0.le
        _ < q t * (1 / (q t * 2 ^ (x.1 : ℕ))) :=
            mul_lt_mul_of_pos_right hα (by positivity)
        _ = 1 / 2 ^ (x.1 : ℕ) := by field_simp
  linarith
