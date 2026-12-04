-- Prove2me | solution 1 for NodeStableProj.Main.lemma_3_3_simplification
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:55:31.213548+00:00
-- url     : https://prove2.me/submissions/0a2fe525-75e7-4f03-9833-2f9af311df03

import Definitions.hex_38.hex_d1.Def_NodeStableProj_Main_SVTWitness
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection

open NodeStableProj.Main

set_option maxHeartbeats 1000000 in
theorem solution : ¬ (∀ (c1 : ℝ) (_hc1 : 0 < c1) (_hacc : SVTAccuracy c1)
    (a : ℝ) (_ha : 0 < a),
    ∃ C : ℝ, 0 < C ∧ ∀ (D Dhat : ℕ) (εt δ : ℝ) (n : ℕ),
      0 < D → D < Dhat → 0 < εt → 0 < δ → δ < 1 →
      2 * c1 * Real.log (9 * n / δ) / εt ≤ (Dhat : ℝ) - D →
      stabEps Dhat εt δ ≤ 1 →
      εt * Real.sqrt Dhat ≤ a →
      stabEps Dhat εt δ ≤ C * (εt * Real.sqrt (Dhat * Real.log (1 / δ)))) := by
  intro h
  have hspec := Classical.choose_spec NodeStableProj.Main.lemma_3_6
  have hc1 : 0 < NodeStableProj.Witness.c1 := hspec.1
  have hacc : SVTAccuracy NodeStableProj.Witness.c1 := hspec.2
  generalize NodeStableProj.Witness.c1 = c1 at hc1 hacc
  obtain ⟨C, hC, hmain⟩ := h c1 hc1 hacc (3/10) (by norm_num)
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = max C 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact le_max_right _ _
  have hCK : C ≤ K := by rw [hK]; exact le_max_left _ _
  have hK0 : 0 < K := by linarith
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨t, ht⟩ : ∃ x : ℝ, x = Real.log 3 / K ^ 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht3 : t ≤ Real.log 3 := by
    rw [ht, div_le_iff₀ (by positivity)]
    have : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    nlinarith
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = Real.exp (-t) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact Real.exp_pos _
  have hδ1 : δ < 1 := by rw [hδ, Real.exp_lt_one_iff]; linarith
  have hlinv : Real.log (1 / δ) = t := by
    rw [one_div, Real.log_inv, hδ, Real.log_exp, neg_neg]
  have hl3 : Real.log (3 / δ) = Real.log 3 + t := by
    rw [Real.log_div (by norm_num) hδ0.ne', hδ, Real.log_exp]; ring
  have hl18 : Real.log (9 * (2:ℕ) / δ) = Real.log 18 + t := by
    rw [Real.log_div (by norm_num) hδ0.ne', hδ, Real.log_exp]; norm_num
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = 2 * c1 * (Real.log 18 + Real.log 3) / (3/10) := ⟨_, rfl⟩
  have h18 : 0 < Real.log 18 := Real.log_pos (by norm_num)
  have hM0 : 0 < M := by
    have : 0 < Real.log 18 + Real.log 3 := by linarith
    rw [hM]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge ((M + 2) ^ 2)
  have hN4 : (4:ℝ) ≤ N := le_trans (by nlinarith) hN
  have hN0 : (0:ℝ) ≤ N := by linarith
  obtain ⟨s, hs⟩ : ∃ x : ℝ, x = Real.sqrt N := ⟨_, rfl⟩
  have hsM : M + 2 ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le hN
  have hs2 : s ^ 2 = N := by rw [hs]; exact Real.sq_sqrt hN0
  have hs0 : 0 < s := by linarith
  obtain ⟨εt, hεt⟩ : ∃ x : ℝ, x = (3/10) / s := ⟨_, rfl⟩
  have hε0 : 0 < εt := by rw [hεt]; positivity
  have hε1 : εt ≤ 3/10 := by
    rw [hεt, div_le_iff₀ hs0]; nlinarith
  have hεs : εt * s = 3/10 := by rw [hεt]; field_simp
  have hD : 1 < N := by
    have : (1:ℝ) < N := by linarith
    exact_mod_cast this
  have hgap : 2 * c1 * Real.log (9 * (2:ℕ) / δ) / εt ≤ (N : ℝ) - (1:ℕ) := by
    rw [hl18, div_le_iff₀ hε0, Nat.cast_one]
    have h1 : 2 * c1 * (Real.log 18 + t) ≤ M * (3/10) := by
      have e : M * (3/10) = 2 * c1 * (Real.log 18 + Real.log 3) := by rw [hM]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : M * (3/10) ≤ ((N:ℝ) - 1) * εt := by
      have e : ((N:ℝ) - 1) * εt = s * (εt * s) - εt := by rw [← hs2]; ring
      rw [e, hεs]
      nlinarith
    exact h1.trans h2
  have hNε : (N:ℝ) * εt ^ 2 = 9/100 := by
    rw [← hs2, show s ^ 2 * εt ^ 2 = (εt * s) ^ 2 by ring, hεs]; norm_num
  have hfirst : εt * Real.sqrt (2 * N * Real.log (3 / δ)) =
      (3/10) * Real.sqrt (2 * (Real.log 3 + t)) := by
    rw [hl3, show (2 : ℝ) * N * (Real.log 3 + t) = N * (2 * (Real.log 3 + t)) by ring,
      Real.sqrt_mul hN0, ← mul_assoc, ← hs, hεs]
  have habs : Real.exp εt - 1 ≤ 2 * εt := by
    have := Real.abs_exp_sub_one_le (x := εt) (by rw [abs_of_pos hε0]; linarith)
    rw [abs_of_pos hε0] at this
    exact (le_abs_self _).trans this
  have hexp1 : 1 ≤ Real.exp εt := Real.one_le_exp hε0.le
  have hsec0 : 0 ≤ (N:ℝ) * εt * (Real.exp εt - 1) / (Real.exp εt + 1) := by
    have : 0 ≤ Real.exp εt - 1 := by linarith
    have : 0 < Real.exp εt + 1 := by linarith
    positivity
  have hsec1 : (N:ℝ) * εt * (Real.exp εt - 1) / (Real.exp εt + 1) ≤ 9/100 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : (N:ℝ) * εt * (Real.exp εt - 1) ≤ N * εt * (2 * εt) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    have h2 : (N:ℝ) * εt * (2 * εt) = 2 * (9/100) := by rw [← hNε]; ring
    nlinarith
  have hlog9 : Real.log 3 ≤ 11/10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.quadratic_le_exp_of_nonneg (x := 1/10) (by norm_num)
    have e : Real.exp (11/10) = Real.exp 1 * Real.exp (1/10) := by
      rw [← Real.exp_add]; norm_num
    rw [e]
    calc (3:ℝ) ≤ 2.718 * (1 + 1/10 + (1/10)^2/2) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (1/10) :=
          mul_le_mul (le_of_lt (lt_trans (by norm_num) h1)) h2 (by norm_num) (Real.exp_pos 1).le
  have hsq1 : Real.sqrt (2 * (Real.log 3 + t)) ≤ 21/10 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hstab : stabEps N εt δ ≤ 1 := by
    unfold stabEps
    linarith [hfirst, mul_le_mul_of_nonneg_left hsq1 (show (0:ℝ) ≤ 3/10 by norm_num)]
  have ha : εt * Real.sqrt N ≤ 3/10 := by rw [← hs, hεs]
  have := hmain 1 N εt δ 2 one_pos hD hε0 hδ0 hδ1 hgap hstab ha
  have hlower : (3/10) * Real.sqrt (2 * Real.log 3) ≤ stabEps N εt δ := by
    unfold stabEps
    have : Real.sqrt (2 * Real.log 3) ≤ Real.sqrt (2 * (Real.log 3 + t)) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith [hfirst, mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 3/10 by norm_num)]
  have hupper : C * (εt * Real.sqrt (N * Real.log (1 / δ))) ≤ (3/10) * Real.sqrt (Real.log 3) := by
    rw [hlinv, Real.sqrt_mul hN0, ← hs, ← mul_assoc εt, hεs, ht, Real.sqrt_div h3.le,
      Real.sqrt_sq hK0.le]
    have e : C * (3 / 10 * (Real.sqrt (Real.log 3) / K)) =
        (C / K) * ((3/10) * Real.sqrt (Real.log 3)) := by ring
    rw [e]
    have : C / K ≤ 1 := (div_le_one hK0).2 hCK
    exact mul_le_of_le_one_left (by positivity) this
  have hlt : Real.sqrt (Real.log 3) < Real.sqrt (2 * Real.log 3) :=
    Real.sqrt_lt_sqrt h3.le (by linarith)
  linarith
