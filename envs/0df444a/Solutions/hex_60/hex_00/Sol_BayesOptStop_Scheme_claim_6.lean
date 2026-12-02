-- Prove2me | solution 1 for BayesOptStop.Scheme.claim_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:16:23.297153+00:00
-- url     : https://prove2.me/submissions/a728e013-3f20-4772-b08e-0b5dc31e4dad

import Mathlib
import Definitions.hex_fc.hex_5a.Def_BayesOptStop_Scheme_Improvement

section
namespace BayesOptStop.Scheme.Dev.C6

lemma etaDown_succ (η : ℝ) (k : ℕ) :
    etaDown η (k + 1) = 1 - (1 - etaDown η k) ^ ((1 : ℝ) / 3) := rfl

lemma key (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (k : ℕ) :
    0 < etaDown η k ∧ etaDown η k < 1 ∧ η / 3 ^ k ≤ etaDown η k := by
  induction k with
  | zero => simp [etaDown, hη0, hη1]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    set e := etaDown η k with he
    have hu0 : 0 < 1 - e := by linarith
    have hu1 : 1 - e < 1 := by linarith
    have hpow : (1 - e) ^ ((1 : ℝ) / 3) < 1 :=
      Real.rpow_lt_one hu0.le hu1 (by norm_num)
    have hpos : 0 < (1 - e) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hu0 _
    -- Bernoulli: u^(1/3) ≤ 1 + (u-1)/3
    have hb : (1 - e) ^ ((1 : ℝ) / 3) ≤ 1 + (1 / 3) * ((1 - e) - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := -e) (p := 1/3) (by linarith)
        (by norm_num) (by norm_num)
      simpa [sub_eq_add_neg] using this
    refine ⟨by rw [etaDown_succ]; linarith, by rw [etaDown_succ]; linarith, ?_⟩
    rw [etaDown_succ, ← he]
    have : η / 3 ^ (k + 1) = (η / 3 ^ k) / 3 := by rw [pow_succ]; field_simp
    rw [this]; linarith

lemma prod_reindex (j : ℕ) (g : ℕ → ℝ) :
    ∏ ℓ ∈ Finset.Icc 1 j, g (j - ℓ + 1) = ∏ k ∈ Finset.range j, g (k + 1) := by
  refine Finset.prod_nbij' (fun ℓ => j - ℓ) (fun k => j - k) ?_ ?_ ?_ ?_ ?_
  · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; simp only [Finset.mem_range]; omega
  · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
  · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; omega
  · intro k hk; simp only [Finset.mem_range] at hk; omega
  · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; congr 1

lemma sum_tri (j : ℕ) : ∑ k ∈ Finset.range j, (k + 1) = j * (j + 1) / 2 := by
  have h : 2 * ∑ k ∈ Finset.range j, (k + 1) = j * (j + 1) := by
    induction j with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  omega

end BayesOptStop.Scheme.Dev.C6

namespace BayesOptStop.Scheme

theorem chk_claim_6 (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (j : ℕ) :
    (∀ ℓ ∈ Finset.Icc 1 j, η / (3 : ℝ) ^ (j - ℓ + 1) ≤ etaDown η (j - ℓ + 1)) ∧
      ∏ ℓ ∈ Finset.Icc 1 j, 1 / etaDown η (j - ℓ + 1) ^ 2 ≤
        (9 : ℝ) ^ (j * (j + 1) / 2) / η ^ (2 * j) := by
  refine ⟨fun ℓ _ => (Dev.C6.key η hη0 hη1 _).2.2, ?_⟩
  rw [Dev.C6.prod_reindex j (fun k => 1 / etaDown η k ^ 2)]
  have hle : ∀ k ∈ Finset.range j, 1 / etaDown η (k + 1) ^ 2 ≤ (9 : ℝ) ^ (k + 1) / η ^ 2 := by
    intro k _
    obtain ⟨h0, h1, h2⟩ := Dev.C6.key η hη0 hη1 (k + 1)
    have h3 : (0 : ℝ) < η / 3 ^ (k + 1) := by positivity
    have : (η / 3 ^ (k + 1)) ^ 2 ≤ etaDown η (k + 1) ^ 2 := pow_le_pow_left₀ h3.le h2 2
    calc 1 / etaDown η (k + 1) ^ 2 ≤ 1 / (η / 3 ^ (k + 1)) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) this
      _ = (9 : ℝ) ^ (k + 1) / η ^ 2 := by
          rw [div_pow, ← pow_mul]
          have : (9 : ℝ) ^ (k + 1) = 3 ^ (2 * (k + 1)) := by rw [pow_mul]; norm_num
          rw [this, mul_comm]; field_simp
  calc _ ≤ ∏ k ∈ Finset.range j, (9 : ℝ) ^ (k + 1) / η ^ 2 :=
        Finset.prod_le_prod (fun k _ => by positivity) hle
    _ = _ := by
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Dev.C6.sum_tri,
          Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]

end BayesOptStop.Scheme
end

theorem solution : type_of% @BayesOptStop.Scheme.chk_claim_6 := @BayesOptStop.Scheme.chk_claim_6
