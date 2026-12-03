-- Prove2me | solution 1 for ImprovedSteinerForest.Main.fixed_scalar_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:01.375158+00:00
-- url     : https://prove2.me/submissions/2e1ff7de-9602-4b29-b0db-43bff1c18615

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
open ImprovedSteinerForest.Main.Certificate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nu_exact : nu = 33801416789463 / 10 ^ 14 := by
  norm_num [nu, wp, menuRows, MenuRow.w]

private theorem cE_nonneg : 0 ≤ cE := by
  norm_num [cE, ws, ε, wb, wg, wr, aHi, η, wp, menuRows, MenuRow.w]

private theorem cZ_nonneg : 0 ≤ cZ := by
  norm_num [cZ, ws, wb, aHi, η, lamcBar, b, aLo, wr, g, wp, menuRows, MenuRow.w]

private theorem fixed_scalar :
    wg + wr + nu = 1 ∧ 0 ≤ cE ∧ 0 ≤ cZ ∧
      rhsCoeff ≤ rStar ∧ nu = 33801416789463 / 10 ^ 14 ∧ nu < 7 / 20 := by
  refine ⟨?_, cE_nonneg, cZ_nonneg, ?_, nu_exact, ?_⟩
  · rw [nu_exact]
    norm_num [wg, wr]
  · rw [rhsCoeff, nu_exact]
    norm_num [ε, wg, wr, η, g, wb, ws, rStar]
  · rw [nu_exact]
    norm_num


open ImprovedSteinerForest.Main.Certificate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem theta_lb_3 : (600000000000 : ℝ) / 10 ^ 12 ≤ theta 3 := by
  norm_num [theta]

private theorem theta_lb_4 : (373407202216 : ℝ) / 10 ^ 12 ≤ theta 4 := by
  change (373407202216 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 4).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((4 : ℝ) / (2 ^ (4 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_5 : (270417268632 : ℝ) / 10 ^ 12 ≤ theta 5 := by
  change (270417268632 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 5).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((5 : ℝ) / (2 ^ (5 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_6 : (240000000000 : ℝ) / 10 ^ 12 ≤ theta 6 := by
  change (240000000000 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 6).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((6 : ℝ) / (2 ^ (6 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_7 : (212347638255 : ℝ) / 10 ^ 12 ≤ theta 7 := by
  change (212347638255 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 7).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((7 : ℝ) / (2 ^ (7 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_8 : (174931709146 : ℝ) / 10 ^ 12 ≤ theta 8 := by
  change (174931709146 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 8).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((8 : ℝ) / (2 ^ (8 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_9 : (148774513727 : ℝ) / 10 ^ 12 ≤ theta 9 := by
  change (148774513727 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 9).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((9 : ℝ) / (2 ^ (9 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_10 : (129444533473 : ℝ) / 10 ^ 12 ≤ theta 10 := by
  change (129444533473 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 10).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((10 : ℝ) / (2 ^ (10 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_11 : (114571360603 : ℝ) / 10 ^ 12 ≤ theta 11 := by
  change (114571360603 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 11).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((11 : ℝ) / (2 ^ (11 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_12 : (108108108108 : ℝ) / 10 ^ 12 ≤ theta 12 := by
  change (108108108108 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 12).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((12 : ℝ) / (2 ^ (12 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_13 : (102770104542 : ℝ) / 10 ^ 12 ≤ theta 13 := by
  change (102770104542 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 13).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((13 : ℝ) / (2 ^ (13 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_14 : (93176676347 : ℝ) / 10 ^ 12 ≤ theta 14 := by
  change (93176676347 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 14).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((14 : ℝ) / (2 ^ (14 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_15 : (85223699296 : ℝ) / 10 ^ 12 ≤ theta 15 := by
  change (85223699296 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 15).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((15 : ℝ) / (2 ^ (15 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_16 : (78523081039 : ℝ) / 10 ^ 12 ≤ theta 16 := by
  change (78523081039 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 16).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((16 : ℝ) / (2 ^ (16 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_17 : (72800316133 : ℝ) / 10 ^ 12 ≤ theta 17 := by
  change (72800316133 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 17).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((17 : ℝ) / (2 ^ (17 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_18 : (67855728996 : ℝ) / 10 ^ 12 ≤ theta 18 := by
  change (67855728996 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 18).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((18 : ℝ) / (2 ^ (18 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_19 : (63540583856 : ℝ) / 10 ^ 12 ≤ theta 19 := by
  change (63540583856 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 19).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((19 : ℝ) / (2 ^ (19 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_21 : (56371882631 : ℝ) / 10 ^ 12 ≤ theta 21 := by
  change (56371882631 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 21).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((21 : ℝ) / (2 ^ (21 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_22 : (53362039527 : ℝ) / 10 ^ 12 ≤ theta 22 := by
  change (53362039527 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 22).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((22 : ℝ) / (2 ^ (22 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_23 : (50657462480 : ℝ) / 10 ^ 12 ≤ theta 23 := by
  change (50657462480 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 23).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((23 : ℝ) / (2 ^ (23 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_24 : (49281314168 : ℝ) / 10 ^ 12 ≤ theta 24 := by
  change (49281314168 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 24).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((24 : ℝ) / (2 ^ (24 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_26 : (45995378495 : ℝ) / 10 ^ 12 ≤ theta 26 := by
  change (45995378495 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 26).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((26 : ℝ) / (2 ^ (26 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_28 : (42119360286 : ℝ) / 10 ^ 12 ≤ theta 28 := by
  change (42119360286 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 28).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((28 : ℝ) / (2 ^ (28 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_30 : (38846006030 : ℝ) / 10 ^ 12 ≤ theta 30 := by
  change (38846006030 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 30).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((30 : ℝ) / (2 ^ (30 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_31 : (37393035658 : ℝ) / 10 ^ 12 ≤ theta 31 := by
  change (37393035658 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 31).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((31 : ℝ) / (2 ^ (31 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_32 : (36044864262 : ℝ) / 10 ^ 12 ≤ theta 32 := by
  change (36044864262 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 32).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((32 : ℝ) / (2 ^ (32 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_33 : (34790545661 : ℝ) / 10 ^ 12 ≤ theta 33 := by
  change (34790545661 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 33).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((33 : ℝ) / (2 ^ (33 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_34 : (33620607128 : ℝ) / 10 ^ 12 ≤ theta 34 := by
  change (33620607128 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 34).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((34 : ℝ) / (2 ^ (34 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_36 : (31501952648 : ℝ) / 10 ^ 12 ≤ theta 36 := by
  change (31501952648 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 36).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((36 : ℝ) / (2 ^ (36 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_37 : (30539716706 : ℝ) / 10 ^ 12 ≤ theta 37 := by
  change (30539716706 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 37).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((37 : ℝ) / (2 ^ (37 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_38 : (29634531480 : ℝ) / 10 ^ 12 ≤ theta 38 := by
  change (29634531480 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 38).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((38 : ℝ) / (2 ^ (38 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem theta_lb_39 : (28781468488 : ℝ) / 10 ^ 12 ≤ theta 39 := by
  change (28781468488 : ℝ) / 10 ^ 12 ≤
    (Finset.Icc 2 39).inf' ⟨2, by simp⟩
      (fun r => max (rho r) ((39 : ℝ) / (2 ^ (39 - r) * (3 * (r : ℝ) - 2) - 1)))
  apply Finset.le_inf'
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  interval_cases r <;> norm_num [rho, max_def]

private theorem fixed_ch : 0 ≤ cH := by
  norm_num [cH, ws, aHi, η, lamcBar, b, aLo, wr, g, wp, menuRows, MenuRow.w]
  linarith only [theta_lb_3, theta_lb_4, theta_lb_5, theta_lb_6, theta_lb_7, theta_lb_8, theta_lb_9, theta_lb_10, theta_lb_11, theta_lb_12, theta_lb_13, theta_lb_14, theta_lb_15, theta_lb_16, theta_lb_17, theta_lb_18, theta_lb_19, theta_lb_21, theta_lb_22, theta_lb_23, theta_lb_24, theta_lb_26, theta_lb_28, theta_lb_30, theta_lb_31, theta_lb_32, theta_lb_33, theta_lb_34, theta_lb_36, theta_lb_37, theta_lb_38, theta_lb_39]


theorem solution :
    wg + wr + nu = 1 ∧ 0 ≤ cE ∧ 0 ≤ cZ ∧ 0 ≤ cH ∧
      rhsCoeff ≤ rStar ∧ nu = 33801416789463 / 10 ^ 14 ∧ nu < 7 / 20 := by
  rcases fixed_scalar with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, fixed_ch, h4, h5, h6⟩

#print axioms solution
