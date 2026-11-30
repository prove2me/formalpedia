-- Prove2me | solution 1 for DerivativeChainPrivate.real_root_w1_tower_bound
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-28T17:07:13.03393+00:00
-- url     : https://prove2.me/submissions/1e24db77-ce98-4361-882f-bd5336dd3113

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

private noncomputable def w1Psi (v : ℝ) : ℝ :=
  if v ≤ (1 : ℝ) / 3 then Real.sqrt (v / 3)
  else (1 : ℝ) / 2 - (3 : ℝ) / 8 * (1 - v) ^ 2

private noncomputable def w1G (t : ℝ) : ℝ :=
  2 * w1Psi t / t

private noncomputable def w1H (t : ℝ) : ℝ :=
  if t ≤ (1 : ℝ) / 3 then 4 / Real.sqrt 3 * Real.sqrt t
  else 4 / 3 + 1 / 4 * Real.log (3 * t) + 3 / 2 * (t - 1 / 3) - 3 / 8 * (t ^ 2 - 1 / 9)

private lemma w1H_13 : w1H (1 / 3) = 4 / 3 := by
  unfold w1H
  rw [if_pos le_rfl, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp; nlinarith [hsq3]

private lemma w1H_step_L (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb13 : b ≤ 1 / 3) :
    (b - a) * w1G b ≤ w1H b - w1H a := by
  unfold w1H w1G w1Psi
  rw [if_pos hb13, if_pos (hab.trans hb13), if_pos hb13]
  have hb_pos : 0 < b := by linarith
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb_pos.le
  rw [Real.sqrt_div hb_pos.le]
  have hdiff :
      (4 / Real.sqrt 3 * Real.sqrt b - 4 / Real.sqrt 3 * Real.sqrt a) -
        (b - a) * (2 * (Real.sqrt b / Real.sqrt 3) / b) =
      2 / (Real.sqrt 3 * b) * (Real.sqrt b - Real.sqrt a) ^ 2 * Real.sqrt b := by
    field_simp
    have : 4 * (Real.sqrt b - Real.sqrt a) * b - Real.sqrt b * (b - a) * 2 =
        Real.sqrt b * (Real.sqrt b - Real.sqrt a) ^ 2 * 2 := by
      set sa : ℝ := Real.sqrt a
      set sb : ℝ := Real.sqrt b
      have ha_eq : a = sa ^ 2 := hsqa.symm
      have hb_eq : b = sb ^ 2 := hsqb.symm
      rw [ha_eq, hb_eq]; ring
    linarith
  have hnn : 0 ≤ 2 / (Real.sqrt 3 * b) * (Real.sqrt b - Real.sqrt a) ^ 2 * Real.sqrt b := by
    positivity
  linarith

private lemma w1H_step_R (a b : ℝ) (ha13 : 1 / 3 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (b - a) * w1G b ≤ w1H b - w1H a := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hHa : w1H a = 4 / 3 + 1 / 4 * Real.log (3 * a) + 3 / 2 * (a - 1 / 3) - 3 / 8 * (a ^ 2 - 1 / 9) := by
    by_cases h : a ≤ 1 / 3
    · have heq : a = 1 / 3 := le_antisymm h ha13
      rw [heq, w1H_13]
      have h3 : (3 : ℝ) * (1 / 3) = 1 := by norm_num
      rw [h3, Real.log_one]; ring
    · unfold w1H; rw [if_neg h]
  have hHb : w1H b = 4 / 3 + 1 / 4 * Real.log (3 * b) + 3 / 2 * (b - 1 / 3) - 3 / 8 * (b ^ 2 - 1 / 9) := by
    by_cases h : b ≤ 1 / 3
    · have heq : b = 1 / 3 := le_antisymm h (ha13.trans hab)
      rw [heq, w1H_13]
      have h3 : (3 : ℝ) * (1 / 3) = 1 := by norm_num
      rw [h3, Real.log_one]; ring
    · unfold w1H; rw [if_neg h]
  have hgb : w1G b = 1 / (4 * b) + 3 / 2 - 3 / 4 * b := by
    unfold w1G w1Psi
    by_cases h : b ≤ 1 / 3
    · have heq : b = 1 / 3 := le_antisymm h (ha13.trans hab)
      rw [if_pos h, heq]
      have h9 : (1 / 3 : ℝ) / 3 = (1 / 3) ^ 2 := by norm_num
      rw [h9, Real.sqrt_sq (by norm_num)]; norm_num
    · rw [if_neg h]; field_simp; ring
  rw [hHa, hHb, hgb]
  have hlog_ineq : 1 - a / b ≤ Real.log (3 * b) - Real.log (3 * a) := by
    have hdiv : Real.log (3 * b) - Real.log (3 * a) = Real.log (b / a) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      congr 1; field_simp
    rw [hdiv]
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
    rwa [inv_div] at h1
  have hlog_scaled : (b - a) * (1 / (4 * b)) ≤ 1 / 4 * (Real.log (3 * b) - Real.log (3 * a)) := by
    have hid : (b - a) * (1 / (4 * b)) = 1 / 4 * (1 - a / b) := by field_simp
    rw [hid]; linarith
  have hpoly : (b - a) * (3 / 2 - 3 / 4 * b) ≤
      3 / 2 * (b - 1 / 3) - 3 / 8 * (b ^ 2 - 1 / 9) -
      (3 / 2 * (a - 1 / 3) - 3 / 8 * (a ^ 2 - 1 / 9)) := by
    nlinarith
  linarith

private lemma w1H_step (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (b - a) * w1G b ≤ w1H b - w1H a := by
  by_cases hb13 : b ≤ 1 / 3
  · exact w1H_step_L a b ha hab hb13
  · by_cases ha13 : 1 / 3 ≤ a
    · exact w1H_step_R a b ha13 hab hb1
    · have h1 := w1H_step_L a (1 / 3) ha (le_of_not_ge ha13) le_rfl
      have h2 := w1H_step_R (1 / 3) b le_rfl (le_of_not_ge hb13) hb1
      have hg13 : w1G (1 / 3) = 2 := by
        unfold w1G w1Psi; rw [if_pos le_rfl]
        have h9 : (1 / 3 : ℝ) / 3 = (1 / 3) ^ 2 := by norm_num
        rw [h9, Real.sqrt_sq (by norm_num)]; norm_num
      have hgb_le2 : w1G b ≤ 2 := by
        unfold w1G w1Psi; rw [if_neg hb13]
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hlen : 0 ≤ 1 / 3 - a := by linarith
      nlinarith

theorem solution (n : ℕ) (hn : 2 ≤ n) (R : ℝ) (hR : 0 < R)
    (G : ℕ → ℝ)
    (hG1 : G 1 = 0)
    (hGn : G n ≤ R / 2)
    (hGm : ∀ m, 2 ≤ m → m ≤ n - 1 →
      let v : ℝ := ((m : ℝ) - 1) / ((n : ℝ) - 1)
      G m ≤ R * (if v ≤ (1 : ℝ) / 3 then Real.sqrt (v / 3)
                 else (1 : ℝ) / 2 - (3 : ℝ) / 8 * (1 - v) ^ 2)) :
    ∑ m ∈ Finset.Icc 2 n,
      (((m : ℝ) / ((m : ℝ) - 1)) * G m - (((m : ℝ) - 1) / (m : ℝ)) * G (m - 1)) <
      ((5 : ℝ) / 2 + (1 : ℝ) / 4 * Real.log 3) * R := by
  have htelesc_all : ∀ N : ℕ, 2 ≤ N →
      ∑ m ∈ Finset.Icc 2 N,
        (((m : ℝ) / ((m : ℝ) - 1)) * G m - (((m : ℝ) - 1) / (m : ℝ)) * G (m - 1)) =
      ((N : ℝ) / ((N : ℝ) - 1)) * G N +
        ∑ m ∈ Finset.Icc 2 (N - 1),
          ((2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1)) * G m := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp [hG1]
    | succ k hk ih =>
      have hIcc1 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      rw [hIcc2, Finset.sum_insert (by simp; omega)]
      have hk1 : ((k : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hk2 : ((k : ℝ) + 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hk3 : ((k : ℝ) ^ 2 - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hcoeff :
          (k : ℝ) / ((k : ℝ) - 1) - (k : ℝ) / ((k : ℝ) + 1) =
            2 * (k : ℝ) / ((k : ℝ) ^ 2 - 1) := by
        field_simp; ring
      push_cast
      have hk_simp : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
      rw [hk_simp]
      linarith [congrArg (· * G k) hcoeff]
  rw [htelesc_all n hn]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  by_cases hn2 : n = 2
  · subst hn2
    simp only [Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 2 - 1), Finset.sum_empty, add_zero]
    push_cast; nlinarith
  by_cases hn3 : n = 3
  · subst hn3
    have hIcc : Finset.Icc 2 (3 - 1) = {2} := by decide
    rw [hIcc, Finset.sum_singleton]
    have hG2 := hGm 2 le_rfl (by omega)
    dsimp only at hG2
    push_cast at hG2 ⊢
    have hcond : ¬ (((2 : ℝ) - 1) / ((3 : ℝ) - 1) ≤ (1 : ℝ) / 3) := by norm_num
    rw [if_neg hcond] at hG2
    nlinarith
  have hn4 : 4 ≤ n := by omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hterm_ge3 : ∀ m ∈ Finset.Icc 3 (n - 1),
      ((2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1)) * G m ≤
        R * (w1H (((m : ℝ) - 1) / ((n : ℝ) - 1)) - w1H (((m : ℝ) - 2) / ((n : ℝ) - 1))) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm3, hmn1⟩
    have hmR3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hmnR : (m : ℝ) ≤ (n : ℝ) - 1 := by
      have : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hmn1
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
    set a : ℝ := ((m : ℝ) - 2) / ((n : ℝ) - 1)
    set b : ℝ := ((m : ℝ) - 1) / ((n : ℝ) - 1)
    have ha_pos : 0 < a := div_pos (by linarith) hn1_pos
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hn1_pos.le
    have hb1 : b ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
    have hGm_b : G m ≤ R * w1Psi b := hGm m (by omega) hmn1
    have hcoeff_pos : 0 ≤ (2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1) :=
      div_nonneg (by linarith) (by nlinarith)
    have hψ_nn : 0 ≤ w1Psi b := by
      unfold w1Psi
      split_ifs with h13
      · exact Real.sqrt_nonneg _
      · have : (1 : ℝ) / 3 < b := not_le.mp h13
        nlinarith
    have hfrac_le : (2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1) * w1Psi b ≤ (b - a) * w1G b := by
      have hba : b - a = 1 / ((n : ℝ) - 1) := by dsimp [a, b]; ring
      have hgb : (b - a) * w1G b = (2 / ((m : ℝ) - 1)) * w1Psi b := by
        unfold w1G; rw [hba]
        have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
        dsimp [b]; field_simp
      rw [hgb]
      have hc : (2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1) ≤ 2 / ((m : ℝ) - 1) := by
        rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
      exact mul_le_mul_of_nonneg_right hc hψ_nn
    have hmvt_ab := w1H_step a b ha_pos hab hb1
    calc
      (2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1) * G m
          ≤ (2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1) * (R * w1Psi b) :=
            mul_le_mul_of_nonneg_left hGm_b hcoeff_pos
      _ = R * ((2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1) * w1Psi b) := by ring
      _ ≤ R * ((b - a) * w1G b) := mul_le_mul_of_nonneg_left hfrac_le hR.le
      _ ≤ R * (w1H b - w1H a) := mul_le_mul_of_nonneg_left hmvt_ab hR.le
  have hsplit : Finset.Icc 2 (n - 1) = insert 2 (Finset.Icc 3 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have htail_sum :
      ∑ m ∈ Finset.Icc 3 (n - 1),
        (w1H (((m : ℝ) - 1) / ((n : ℝ) - 1)) - w1H (((m : ℝ) - 2) / ((n : ℝ) - 1))) =
      w1H (((n : ℝ) - 2) / ((n : ℝ) - 1)) - w1H (1 / ((n : ℝ) - 1)) := by
    have hnat : ∀ (k : ℕ), 3 ≤ k →
        ∑ m ∈ Finset.Icc 3 k,
          (w1H (((m : ℝ) - 1) / ((n : ℝ) - 1)) - w1H (((m : ℝ) - 2) / ((n : ℝ) - 1))) =
        w1H (((k : ℝ) - 1) / ((n : ℝ) - 1)) - w1H (1 / ((n : ℝ) - 1)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        norm_num
      | succ j hj ih =>
        have hI : Finset.Icc 3 (j + 1) = insert (j + 1) (Finset.Icc 3 j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih]
        push_cast
        have h1 : (((j : ℝ) + 1 - 2) / ((n : ℝ) - 1)) = ((j : ℝ) - 1) / ((n : ℝ) - 1) := by ring
        rw [h1]; ring
    have h := hnat (n - 1) (by omega)
    rw [h]
    have hcast : (((n - 1 : ℕ) : ℝ) - 1) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    rw [hcast]
  have hsum_ge3 :
      ∑ m ∈ Finset.Icc 3 (n - 1), ((2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1)) * G m ≤
        R * (w1H (((n : ℝ) - 2) / ((n : ℝ) - 1)) - w1H (1 / ((n : ℝ) - 1))) := by
    calc
      ∑ m ∈ Finset.Icc 3 (n - 1), ((2 * (m : ℝ)) / ((m : ℝ) ^ 2 - 1)) * G m
          ≤ ∑ m ∈ Finset.Icc 3 (n - 1),
              R * (w1H (((m : ℝ) - 1) / ((n : ℝ) - 1)) - w1H (((m : ℝ) - 2) / ((n : ℝ) - 1))) :=
            Finset.sum_le_sum hterm_ge3
      _ = R * ∑ m ∈ Finset.Icc 3 (n - 1),
              (w1H (((m : ℝ) - 1) / ((n : ℝ) - 1)) - w1H (((m : ℝ) - 2) / ((n : ℝ) - 1))) := by
            rw [← Finset.mul_sum]
      _ = R * (w1H (((n : ℝ) - 2) / ((n : ℝ) - 1)) - w1H (1 / ((n : ℝ) - 1))) := by
            rw [htail_sum]
  have hH_le_H1 : w1H (((n : ℝ) - 2) / ((n : ℝ) - 1)) ≤ w1H 1 := by
    have ha_pos : 0 < ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
      apply div_pos _ hn1_pos
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hab : ((n : ℝ) - 2) / ((n : ℝ) - 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
    have hm := w1H_step (((n : ℝ) - 2) / ((n : ℝ) - 1)) 1 ha_pos hab le_rfl
    have hg1 : 0 ≤ w1G 1 := by
      unfold w1G w1Psi; rw [if_neg (by norm_num)]; norm_num
    nlinarith
  have hH1 : w1H 1 = 2 + 1 / 4 * Real.log 3 := by
    unfold w1H; rw [if_neg (by norm_num)]; simp only [mul_one]; ring
  have hH_start : w1H (1 / ((n : ℝ) - 1)) = 4 / Real.sqrt (3 * ((n : ℝ) - 1)) := by
    have hle13 : 1 / ((n : ℝ) - 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hn1_pos (by norm_num : (0 : ℝ) < 3)]
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    unfold w1H
    rw [if_pos hle13, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num)]
    have hs1 : Real.sqrt 3 ≠ 0 := hsq3_pos.ne'
    have hs2 : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
    field_simp
  have hG2 := hGm 2 le_rfl (by omega)
  dsimp only at hG2
  push_cast at hG2
  have h1n_le13 : ((2 : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hn1_pos (by norm_num : (0 : ℝ) < 3)]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  rw [if_pos h1n_le13] at hG2
  have h2term :
      (n : ℝ) / ((n : ℝ) - 1) * G n + (2 * (2 : ℝ)) / ((2 : ℝ) ^ 2 - 1) * G 2 <
        R * (1 / 2 + 4 / Real.sqrt (3 * ((n : ℝ) - 1))) := by
    have hGn_bound : (n : ℝ) / ((n : ℝ) - 1) * G n ≤ R * (1 / 2 + 1 / (2 * ((n : ℝ) - 1))) := by
      have hn_div : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := div_nonneg (by linarith) hn1_pos.le
      have h1 := mul_le_mul_of_nonneg_left hGn hn_div
      have hid : (n : ℝ) / ((n : ℝ) - 1) * (R / 2) = R * (1 / 2 + 1 / (2 * ((n : ℝ) - 1))) := by
        field_simp; ring
      linarith
    have hG2_bound : (2 * (2 : ℝ)) / ((2 : ℝ) ^ 2 - 1) * G 2 ≤
        R * (4 / (3 * Real.sqrt (3 * ((n : ℝ) - 1)))) := by
      have h1 : (2 * (2 : ℝ)) / ((2 : ℝ) ^ 2 - 1) = 4 / 3 := by norm_num
      rw [h1]
      have hsq : Real.sqrt ((((2 : ℝ) - 1) / ((n : ℝ) - 1)) / 3) =
          1 / Real.sqrt (3 * ((n : ℝ) - 1)) := by
        have h21 : (((2 : ℝ) - 1) / ((n : ℝ) - 1)) / 3 = 1 / (3 * ((n : ℝ) - 1)) := by
          field_simp; ring
        rw [h21, Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [hsq] at hG2
      have hmul := mul_le_mul_of_nonneg_left hG2 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      have heq : 4 / 3 * (R * (1 / Real.sqrt (3 * ((n : ℝ) - 1)))) =
          R * (4 / (3 * Real.sqrt (3 * ((n : ℝ) - 1)))) := by ring
      linarith
    have hstrict : 1 / (2 * ((n : ℝ) - 1)) + 4 / (3 * Real.sqrt (3 * ((n : ℝ) - 1))) <
        4 / Real.sqrt (3 * ((n : ℝ) - 1)) := by
      set s : ℝ := Real.sqrt (3 * ((n : ℝ) - 1))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs_sq : s ^ 2 = 3 * ((n : ℝ) - 1) := Real.sq_sqrt (by linarith)
      have hs_ge3 : 3 ≤ s := by
        have h9 : (3 : ℝ) ^ 2 ≤ s ^ 2 := by
          rw [hs_sq]
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          linarith
        nlinarith
      have hn1_eq : (n : ℝ) - 1 = s ^ 2 / 3 := by linarith
      rw [hn1_eq]
      have hdiff : 4 / s - (1 / (2 * (s ^ 2 / 3)) + 4 / (3 * s)) = (16 * s - 9) / (6 * s ^ 2) := by
        field_simp; ring
      have hpos : 0 < (16 * s - 9) / (6 * s ^ 2) := div_pos (by linarith) (by positivity)
      linarith
    have hmul := mul_lt_mul_of_pos_left hstrict hR
    linarith
  have hfinal_sum :
      R * (w1H (((n : ℝ) - 2) / ((n : ℝ) - 1)) - w1H (1 / ((n : ℝ) - 1))) ≤
        R * (2 + 1 / 4 * Real.log 3 - 4 / Real.sqrt (3 * ((n : ℝ) - 1))) := by
    rw [hH_start]
    apply mul_le_mul_of_nonneg_left _ hR.le
    linarith
  push_cast at h2term ⊢
  linarith

