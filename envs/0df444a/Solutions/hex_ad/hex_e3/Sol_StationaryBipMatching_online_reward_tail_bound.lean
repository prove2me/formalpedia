-- Prove2me | solution 1 for StationaryBipMatching.online_reward_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:34.312738+00:00
-- url     : https://prove2.me/submissions/34363257-9934-4952-beb8-fe3dff481a25

import Theorems.hex_c2.hex_4a.Thm_StationaryBipMatching_poisson_clipped_bound

open StationaryBipMatching MeasureTheory ProbabilityTheory
open scoped NNReal

theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.onFeasible x)
    (j : Fin k) (w : ℝ) :
    (1 - 1 / Real.exp 1) * ((∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), x.edge i j) / M.onRate j)
      ≤ M.expMinR x j w := by
  classical
  let H := Finset.univ.filter (fun i => w ≤ M.reward i j)
  let r := fun i => (x.abandon i / M.patience i).toNNReal
  let p := fun i => if i ∈ H then M.pOn x i j else 0
  let z := (∑ i ∈ H, x.edge i j) / M.onRate j
  have hr (i) : 0 ≤ x.abandon i / M.patience i := div_nonneg (hx.1.2.2.2 i) (M.patience_pos i).le
  have he (i) : 0 ≤ x.edge i j / M.onRate j := div_nonneg (hx.1.2.2.1 i j) (M.onRate_pos j).le
  have hmatch (i) : M.pOn x i j * (r i : ℝ) = x.edge i j / M.onRate j := by
    simp only [Market.pOn,r,Real.coe_toNNReal _ (hr i)]
    by_cases h : x.abandon i / M.patience i = 0
    · have h' := hx.2 i j
      rw [h] at h'
      simp [h,le_antisymm h' (he i)]
    exact div_mul_cancel₀ _ h
  have hp (i) : 0 ≤ p i ∧ p i ≤ 1 := by
    by_cases h : i ∈ H
    · simp only [p,if_pos h,Market.pOn]
      refine ⟨div_nonneg (he i) (hr i), ?_⟩
      by_cases h' : x.abandon i / M.patience i = 0
      · simp [h']
      exact (div_le_one (lt_of_le_of_ne (hr i) (Ne.symm h'))).mpr (hx.2 i j)
    · simp [p,h]
  have hs : ∑ i, p i * (r i : ℝ) = z := by
    simp [p,ite_mul,← Finset.sum_filter,hmatch,z,Finset.sum_div]
  have hz : 0 ≤ z := div_nonneg (Finset.sum_nonneg fun i _ => hx.1.2.2.1 i j) (M.onRate_pos j).le
  have hz' : z ≤ 1 := (div_le_one (M.onRate_pos j)).mpr (le_trans (hx.1.2.1 j H)
    (by nlinarith [Real.exp_pos (-(∑ i ∈ H, M.offRate i / M.patience i)),M.onRate_pos j,
      mul_nonneg (M.onRate_pos j).le (Real.exp_pos (-(∑ i ∈ H, M.offRate i / M.patience i))).le]))
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ)) (sub_nonneg.mpr hz') hz (sub_add_cancel 1 z)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_neg_one,Real.exp_zero,mul_one,Real.exp_neg] at hc
  have htail := poisson_clipped_bound r p hp
  rw [hs] at htail
  apply le_trans (show (1 - 1 / Real.exp 1) * z ≤ 1 - Real.exp (-z) by
    rw [one_div,Real.exp_neg]; nlinarith)
  simpa only [p,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,H,r,Market.expMinR] using htail
