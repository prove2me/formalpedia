-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_4_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-10T05:12:14.589108+00:00
-- url     : https://prove2.me/submissions/b07f0dfc-6ebd-4fec-b7cb-6e401dd7caa0

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

set_option autoImplicit false

open RamanujanLostNotebook.PartI

section Entry941Helpers

private noncomputable def lhsTerm (q a : ℂ) (n : ℕ) : ℂ :=
  (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ ((n * (n + 1)) / 2))) / (qPoch ((-a) * q) q n))

private lemma tri_succ (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + (n + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]

private lemma pent_succ (n : ℕ) :
    (n + 1) * (3 * (n + 1) + 1) / 2 = n * (3 * n + 1) / 2 + 3 * n + 2 := by
  have h : (n + 1) * (3 * (n + 1) + 1) = n * (3 * n + 1) + (3 * n + 2) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
  omega

private lemma tri_ge_mul {K n : ℕ} (hn : 2 * K ≤ n) :
    K * n ≤ n * (n + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
  nlinarith

private lemma pent_ge_mul {K n : ℕ} (hn : K ≤ n) :
    K * n ≤ n * (3 * n + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
  nlinarith

private lemma qPoch_succ_right (x q : ℂ) (n : ℕ) :
    qPoch x q (n + 1) = qPoch x q n * (1 - x * q ^ n) := by
  dsimp [qPoch]
  exact Finset.prod_range_succ _ n

private lemma qPoch_succ_left (x q : ℂ) (n : ℕ) :
    qPoch x q (n + 1) = (1 - x) * qPoch (x * q) q n := by
  dsimp [qPoch]
  rw [Finset.prod_range_succ' (fun k => 1 - x * q ^ k) n]
  have hprod : (∏ k ∈ Finset.range n, (1 - x * q ^ (k + 1))) =
      ∏ k ∈ Finset.range n, (1 - x * q * q ^ k) :=
    Finset.prod_congr rfl (fun k _ => by rw [pow_succ]; ring)
  rw [hprod]
  ring

private lemma qPoch_ne_zero {q a : ℂ}
    (hden : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (n : ℕ) :
    qPoch ((-a) * q) q n ≠ 0 := by
  dsimp [qPoch]
  refine Finset.prod_ne_zero_iff.mpr (fun k _ => ?_)
  convert hden k using 1
  ring

private lemma hden_shift {q a : ℂ}
    (hden : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (m : ℕ) :
    ∀ k : ℕ, 1 + (a * q ^ m) * q ^ (k + 1) ≠ 0 := by
  intro k
  convert hden (m + k) using 1
  rw [show m + k + 1 = m + (k + 1) by omega, pow_add]
  ring

private lemma norm_one_add_ge_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖1 + z‖ := by
  have h1 : ‖(1 : ℂ)‖ ≤ ‖(1 + z) + (-z)‖ := by simp
  have h2 : ‖(1 + z) + (-z)‖ ≤ ‖1 + z‖ + ‖-z‖ := norm_add_le (1 + z) (-z)
  rw [norm_one] at h1
  rw [norm_neg] at h2
  linarith

private lemma exists_cutoff (q : ℂ) (hq : ‖q‖ < 1) (C : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → C * ‖q‖ ^ k ≤ 1 / 2 := by
  have hpow : Filter.Tendsto (fun k : ℕ => ‖q‖ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hmul : Filter.Tendsto (fun k : ℕ => C * ‖q‖ ^ k) Filter.atTop (nhds 0) := by
    simpa using hpow.const_mul C
  have hev : ∀ᶠ k : ℕ in Filter.atTop, C * ‖q‖ ^ k < 1 / 2 :=
    hmul.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rcases Filter.eventually_atTop.mp hev with ⟨K, hK⟩
  exact ⟨K, fun k hk => (hK k hk).le⟩

private lemma summable_ch09GTerm (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (ch09GTerm q a) := by
  rcases exists_cutoff q hq (‖a‖ ^ 3) with ⟨K, hK⟩
  have hgeom : Summable (fun n : ℕ => (1 + ‖a‖ ^ 2) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 + ‖a‖ ^ 2)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [Filter.eventually_ge_atTop K] with n hn
  dsimp [ch09GTerm]
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hqp : ‖q‖ ^ ((n * (3 * n + 1)) / 2) ≤ ‖q‖ ^ (K * n) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (pent_ge_mul hn)
  have h1 : ‖a‖ ^ (3 * n) * ‖q‖ ^ ((n * (3 * n + 1)) / 2) ≤ (1 / 2 : ℝ) ^ n := by
    calc ‖a‖ ^ (3 * n) * ‖q‖ ^ ((n * (3 * n + 1)) / 2)
        ≤ ‖a‖ ^ (3 * n) * ‖q‖ ^ (K * n) :=
          mul_le_mul_of_nonneg_left hqp (by positivity)
      _ = (‖a‖ ^ 3 * ‖q‖ ^ K) ^ n := by rw [pow_mul, pow_mul, ← mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (hK K le_rfl) n
  have h2 : ‖1 - a ^ 2 * q ^ (2 * n + 1)‖ ≤ 1 + ‖a‖ ^ 2 := by
    have htri : ‖1 - a ^ 2 * q ^ (2 * n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖a ^ 2 * q ^ (2 * n + 1)‖ :=
      norm_sub_le 1 (a ^ 2 * q ^ (2 * n + 1))
    rw [norm_one, norm_mul, norm_pow, norm_pow] at htri
    have hq_le : ‖q‖ ^ (2 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have haq : ‖a‖ ^ 2 * ‖q‖ ^ (2 * n + 1) ≤ ‖a‖ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hq_le (by positivity)
    linarith
  calc ‖a‖ ^ (3 * n) * ‖q‖ ^ (n * (3 * n + 1) / 2) * ‖1 - a ^ 2 * q ^ (2 * n + 1)‖
      ≤ (1 / 2 : ℝ) ^ n * (1 + ‖a‖ ^ 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (1 + ‖a‖ ^ 2) * (1 / 2 : ℝ) ^ n := by ring

private lemma norm_qPoch_ge_of_small {q b : ℂ} (hq : ‖q‖ < 1) (hb : ‖b‖ ≤ 1 / 2) (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ ‖qPoch ((-b) * q) q n‖ := by
  induction n with
  | zero =>
    dsimp [qPoch]
    simp
  | succ m ih =>
    rw [qPoch_succ_right, norm_mul, pow_succ]
    have hfac : (1 / 2 : ℝ) ≤ ‖1 - (-b * q) * q ^ m‖ := by
      have heq : 1 - (-b * q) * q ^ m = 1 + b * q ^ (m + 1) := by rw [pow_succ]; ring
      rw [heq]
      refine norm_one_add_ge_half ?_
      rw [norm_mul, norm_pow]
      have hq_le : ‖q‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      calc ‖b‖ * ‖q‖ ^ (m + 1) ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left hq_le (norm_nonneg b)
        _ ≤ 1 / 2 := by linarith
    exact mul_le_mul ih hfac (by norm_num) (norm_nonneg _)

private lemma norm_qPoch_eventually_ge (q a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) {K : ℕ} (hK : ‖a‖ * ‖q‖ ^ K ≤ 1 / 2) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ n : ℕ, K ≤ n → P₀ * (1 / 2 : ℝ) ^ n ≤ ‖qPoch ((-a) * q) q n‖ := by
  let P₀ : ℝ := ∏ k ∈ Finset.range K, ‖1 - ((-a) * q) * q ^ k‖
  have hP₀_pos : 0 < P₀ := by
    dsimp [P₀]
    refine Finset.prod_pos (fun k _ => norm_pos_iff.mpr ?_)
    convert hden k using 1
    ring
  refine ⟨P₀, hP₀_pos, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsplit : qPoch ((-a) * q) q (K + m) =
      (∏ k ∈ Finset.range K, (1 - ((-a) * q) * q ^ k)) *
        qPoch ((-(a * q ^ K)) * q) q m := by
    dsimp [qPoch]
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [pow_add]
    ring
  rw [hsplit, norm_mul]
  have hfirst : ‖∏ k ∈ Finset.range K, (1 - ((-a) * q) * q ^ k)‖ = P₀ := by
    dsimp [P₀]
    exact norm_prod _ _
  rw [hfirst]
  have hb : ‖a * q ^ K‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_pow]
    exact hK
  have htail : (1 / 2 : ℝ) ^ m ≤ ‖qPoch ((-(a * q ^ K)) * q) q m‖ :=
    norm_qPoch_ge_of_small hq hb m
  have hpow_le : (1 / 2 : ℝ) ^ (K + m) ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left m K)
  calc P₀ * (1 / 2 : ℝ) ^ (K + m)
      ≤ P₀ * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hpow_le hP₀_pos.le
    _ ≤ P₀ * ‖qPoch ((-(a * q ^ K)) * q) q m‖ :=
        mul_le_mul_of_nonneg_left htail hP₀_pos.le

private lemma summable_lhsTerm (q a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) :
    Summable (lhsTerm q a) := by
  rcases exists_cutoff q hq (max ‖a‖ (2 * ‖a‖ ^ 2)) with ⟨K, hK⟩
  have hKa : ‖a‖ * ‖q‖ ^ K ≤ 1 / 2 := by
    have hm : ‖a‖ ≤ max ‖a‖ (2 * ‖a‖ ^ 2) := le_max_left _ _
    exact le_trans (mul_le_mul_of_nonneg_right hm (by positivity)) (hK K le_rfl)
  have hKa2 : 2 * ‖a‖ ^ 2 * ‖q‖ ^ K ≤ 1 / 2 := by
    have hm : 2 * ‖a‖ ^ 2 ≤ max ‖a‖ (2 * ‖a‖ ^ 2) := le_max_right _ _
    exact le_trans (mul_le_mul_of_nonneg_right hm (by positivity)) (hK K le_rfl)
  rcases norm_qPoch_eventually_ge q a hq hden hKa with ⟨P₀, hP₀_pos, hP₀_ge⟩
  have hgeom : Summable (fun n : ℕ => P₀⁻¹ * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left P₀⁻¹
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * K)] with n hn
  dsimp [lhsTerm]
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow]
  have hnK : K ≤ n := by omega
  have hden_ge : P₀ * (1 / 2 : ℝ) ^ n ≤ ‖qPoch ((-a) * q) q n‖ := hP₀_ge n hnK
  have hden_pos : 0 < P₀ * (1 / 2 : ℝ) ^ n := by positivity
  have hqp : ‖q‖ ^ ((n * (n + 1)) / 2) ≤ ‖q‖ ^ (K * n) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (tri_ge_mul hn)
  have hdiv : ‖a‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1) / 2) / ‖qPoch ((-a) * q) q n‖ ≤
      ‖a‖ ^ (2 * n) * ‖q‖ ^ (K * n) / (P₀ * (1 / 2 : ℝ) ^ n) := by
    have hnum : ‖a‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1) / 2) ≤ ‖a‖ ^ (2 * n) * ‖q‖ ^ (K * n) :=
      mul_le_mul_of_nonneg_left hqp (by positivity)
    exact div_le_div₀ (by positivity) hnum hden_pos hden_ge
  have halg : ‖a‖ ^ (2 * n) * ‖q‖ ^ (K * n) / (P₀ * (1 / 2 : ℝ) ^ n) =
      P₀⁻¹ * (2 * ‖a‖ ^ 2 * ‖q‖ ^ K) ^ n := by
    have hhalf_ne : ((1 / 2 : ℝ) ^ n) ≠ 0 := by positivity
    rw [pow_mul, pow_mul, ← mul_pow,
      show (2 : ℝ) * ‖a‖ ^ 2 * ‖q‖ ^ K = 2 * (‖a‖ ^ 2 * ‖q‖ ^ K) by ring,
      mul_pow (2 : ℝ)]
    field_simp [hP₀_pos.ne', hhalf_ne]
    rw [mul_assoc _ ((1 / 2 : ℝ) ^ n) (2 ^ n), ← mul_pow]
    norm_num
  calc ‖a‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1) / 2) / ‖qPoch ((-a) * q) q n‖
      ≤ P₀⁻¹ * (2 * ‖a‖ ^ 2 * ‖q‖ ^ K) ^ n := by rwa [halg] at hdiv
    _ ≤ P₀⁻¹ * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hKa2 n) (by positivity)

private lemma norm_tsum_lhsTerm_le_two {q b : ℂ} (hq : ‖q‖ < 1) (hb : ‖b‖ ≤ 1 / 2) :
    ‖∑' n : ℕ, lhsTerm q b n‖ ≤ 2 := by
  have hbound : ∀ n : ℕ, ‖lhsTerm q b n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    dsimp [lhsTerm]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_pow]
    have hden_ge : (1 / 2 : ℝ) ^ n ≤ ‖qPoch ((-b) * q) q n‖ :=
      norm_qPoch_ge_of_small hq hb n
    have hden_pos : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have hnum_le : ‖b‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1) / 2) ≤ (1 / 4 : ℝ) ^ n := by
      have hq1 : ‖q‖ ^ (n * (n + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have hb2 : ‖b‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg b]
      calc ‖b‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1) / 2)
          ≤ ‖b‖ ^ (2 * n) * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = (‖b‖ ^ 2) ^ n := by rw [mul_one, pow_mul]
        _ ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hb2 n
    calc ‖b‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1) / 2) / ‖qPoch ((-b) * q) q n‖
        ≤ (1 / 4 : ℝ) ^ n / (1 / 2 : ℝ) ^ n :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = (1 / 2 : ℝ) ^ n := by rw [← div_pow]; norm_num
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_norm : Summable (fun n : ℕ => ‖lhsTerm q b n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgeom
  calc ‖∑' n : ℕ, lhsTerm q b n‖
      ≤ ∑' n : ℕ, ‖lhsTerm q b n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n := hsum_norm.tsum_le_tsum hbound hgeom
    _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma partial_lhs_rec {q a : ℂ}
    (hden : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), lhsTerm q a n) - (1 - a ^ 2 * q) -
        a ^ 3 * q ^ 2 * (∑ n ∈ Finset.range N, lhsTerm q (a * q) n) =
      a ^ 2 * q ^ (N + 1) * lhsTerm q a N := by
  induction N with
  | zero =>
    simp [lhsTerm, qPoch]
  | succ N ih =>
    rw [Finset.sum_range_succ (lhsTerm q a) (N + 1),
      Finset.sum_range_succ (lhsTerm q (a * q)) N]
    have hstep :
        (∑ n ∈ Finset.range (N + 1), lhsTerm q a n + lhsTerm q a (N + 1)) - (1 - a ^ 2 * q) -
          a ^ 3 * q ^ 2 * (∑ n ∈ Finset.range N, lhsTerm q (a * q) n + lhsTerm q (a * q) N) =
        ((∑ n ∈ Finset.range (N + 1), lhsTerm q a n) - (1 - a ^ 2 * q) -
          a ^ 3 * q ^ 2 * (∑ n ∈ Finset.range N, lhsTerm q (a * q) n)) +
          lhsTerm q a (N + 1) - a ^ 3 * q ^ 2 * lhsTerm q (a * q) N := by
      ring
    rw [hstep, ih]
    have hP_ne : qPoch ((-a) * q) q N ≠ 0 := qPoch_ne_zero hden N
    have h1_ne : 1 + a * q ^ (N + 1) ≠ 0 := hden N
    have h0_ne : 1 + a * q ≠ 0 := by simpa [pow_one] using hden 0
    have hP_right : qPoch ((-a) * q) q (N + 1) =
        qPoch ((-a) * q) q N * (1 + a * q ^ (N + 1)) := by
      rw [qPoch_succ_right]
      congr 1
      rw [pow_succ]
      ring
    have hP_left : qPoch ((-a) * q) q (N + 1) =
        (1 + a * q) * qPoch ((-(a * q)) * q) q N := by
      rw [qPoch_succ_left]
      congr 1
      · ring
      · congr 1
        ring
    have hQ_eq : qPoch ((-(a * q)) * q) q N =
        qPoch ((-a) * q) q N * (1 + a * q ^ (N + 1)) / (1 + a * q) := by
      have hPQ : (1 + a * q) * qPoch ((-(a * q)) * q) q N =
          qPoch ((-a) * q) q N * (1 + a * q ^ (N + 1)) := by
        rw [← hP_left, ← hP_right]
      rw [eq_div_iff h0_ne]
      linear_combination hPQ
    have hterm_next : lhsTerm q a (N + 1) =
        -(a ^ 2 * q ^ (N + 1)) / (1 + a * q ^ (N + 1)) * lhsTerm q a N := by
      dsimp [lhsTerm]
      rw [tri_succ N, hP_right, pow_succ (-1 : ℂ),
        show 2 * (N + 1) = 2 * N + 2 by ring, pow_add a (2 * N) 2,
        pow_add q ((N * (N + 1)) / 2) (N + 1)]
      field_simp [hP_ne, h1_ne]
    have hterm_shift : a ^ 3 * q ^ 2 * lhsTerm q (a * q) N =
        a ^ 3 * q ^ 2 * (q ^ N) ^ 2 * (1 + a * q) / (1 + a * q ^ (N + 1)) * lhsTerm q a N := by
      dsimp [lhsTerm]
      rw [hQ_eq, mul_pow a q (2 * N), show 2 * N = N * 2 by ring, pow_mul q N 2]
      field_simp [hP_ne, h1_ne, h0_ne]
    rw [hterm_next, hterm_shift, pow_succ q (N + 1)]
    field_simp [h1_ne]
    ring

private lemma tsum_lhs_rec {q a : ℂ} (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) :
    (∑' n : ℕ, lhsTerm q a n) =
      (1 - a ^ 2 * q) + a ^ 3 * q ^ 2 * (∑' n : ℕ, lhsTerm q (a * q) n) := by
  have hs1 : Summable (lhsTerm q a) := summable_lhsTerm q a hq hden
  have hs2 : Summable (lhsTerm q (a * q)) :=
    summable_lhsTerm q (a * q) hq (by simpa [pow_one] using hden_shift hden 1)
  have ht1 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), lhsTerm q a n)
      Filter.atTop (nhds (∑' n : ℕ, lhsTerm q a n)) :=
    hs1.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have ht2 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, lhsTerm q (a * q) n)
      Filter.atTop (nhds (∑' n : ℕ, lhsTerm q (a * q) n)) :=
    hs2.hasSum.tendsto_sum_nat
  have hlhs : Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), lhsTerm q a n) - (1 - a ^ 2 * q) -
        a ^ 3 * q ^ 2 * (∑ n ∈ Finset.range N, lhsTerm q (a * q) n))
      Filter.atTop
      (nhds ((∑' n : ℕ, lhsTerm q a n) - (1 - a ^ 2 * q) -
        a ^ 3 * q ^ 2 * (∑' n : ℕ, lhsTerm q (a * q) n))) :=
    (ht1.sub_const (1 - a ^ 2 * q)).sub (ht2.const_mul (a ^ 3 * q ^ 2))
  have hq_zero : Filter.Tendsto (fun N : ℕ => q ^ (N + 1)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (Filter.tendsto_add_atTop_nat 1)
    exact hp.congr (fun N => by simp [norm_pow])
  have hrhs : Filter.Tendsto
      (fun N : ℕ => a ^ 2 * q ^ (N + 1) * lhsTerm q a N)
      Filter.atTop (nhds 0) := by
    have hm := (hq_zero.const_mul (a ^ 2)).mul hs1.tendsto_atTop_zero
    simpa using hm
  have hrhs' := hrhs.congr (fun N => (partial_lhs_rec hden N).symm)
  have heq := tendsto_nhds_unique hlhs hrhs'
  linear_combination heq

private lemma tsum_lhs_iter {q a : ℂ} (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (K : ℕ) :
    (∑' n : ℕ, lhsTerm q a n) =
      (∑ k ∈ Finset.range K, ch09GTerm q a k) +
        a ^ (3 * K) * q ^ ((K * (3 * K + 1)) / 2) *
          (∑' n : ℕ, lhsTerm q (a * q ^ K) n) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [ih, tsum_lhs_rec hq (hden_shift hden K), Finset.sum_range_succ, pent_succ K]
    dsimp [ch09GTerm]
    rw [mul_pow a (q ^ K) 2, mul_pow a (q ^ K) 3, ← pow_mul q K 2, ← pow_mul q K 3,
      show a * q ^ K * q = a * q ^ (K + 1) by rw [pow_succ]; ring,
      show 3 * (K + 1) = 3 * K + 3 by ring,
      pow_add a (3 * K) 3,
      show K * (3 * K + 1) / 2 + 3 * K + 2 = (K * (3 * K + 1) / 2) + (3 * K + 2) by omega,
      pow_add q (K * (3 * K + 1) / 2) (3 * K + 2),
      pow_add q (3 * K) 2,
      pow_add q (2 * K) 1, pow_one, mul_comm K 2, mul_comm K 3]
    ring

end Entry941Helpers

theorem solution (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ ((n * (n + 1)) / 2))) / (qPoch ((-a) * q) q n))) ∧
    Summable (ch09GTerm q a) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ ((n * (n + 1)) / 2))) / (qPoch ((-a) * q) q n))) = (ch09G q a) := by
  have hs_lhs : Summable (lhsTerm q a) := summable_lhsTerm q a hq hden
  have hs_rhs : Summable (ch09GTerm q a) := summable_ch09GTerm q a hq
  refine ⟨hs_lhs, hs_rhs, ?_⟩
  change (∑' n : ℕ, lhsTerm q a n) = ∑' n : ℕ, ch09GTerm q a n
  rcases exists_cutoff q hq (max ‖a‖ (‖a‖ ^ 3)) with ⟨K₀, hK₀⟩
  have hrem_zero : Filter.Tendsto
      (fun K : ℕ => a ^ (3 * K) * q ^ ((K * (3 * K + 1)) / 2) *
        (∑' n : ℕ, lhsTerm q (a * q ^ K) n))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Filter.Tendsto (fun K : ℕ => 2 * (1 / 2 : ℝ) ^ K) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 2
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [Filter.eventually_ge_atTop K₀] with K hK
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_pow, norm_pow]
    have hb : ‖a * q ^ K‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow]
      have hm : ‖a‖ ≤ max ‖a‖ (‖a‖ ^ 3) := le_max_left _ _
      exact le_trans (mul_le_mul_of_nonneg_right hm (by positivity)) (hK₀ K hK)
    have hF_le : ‖∑' n : ℕ, lhsTerm q (a * q ^ K) n‖ ≤ 2 :=
      norm_tsum_lhsTerm_le_two hq hb
    have hKa3 : ‖a‖ ^ 3 * ‖q‖ ^ K₀ ≤ 1 / 2 := by
      have hm : ‖a‖ ^ 3 ≤ max ‖a‖ (‖a‖ ^ 3) := le_max_right _ _
      exact le_trans (mul_le_mul_of_nonneg_right hm (by positivity)) (hK₀ K₀ le_rfl)
    have hqp : ‖q‖ ^ ((K * (3 * K + 1)) / 2) ≤ ‖q‖ ^ (K₀ * K) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (pent_ge_mul hK)
    have hpref : ‖a‖ ^ (3 * K) * ‖q‖ ^ ((K * (3 * K + 1)) / 2) ≤ (1 / 2 : ℝ) ^ K := by
      calc ‖a‖ ^ (3 * K) * ‖q‖ ^ ((K * (3 * K + 1)) / 2)
          ≤ ‖a‖ ^ (3 * K) * ‖q‖ ^ (K₀ * K) :=
            mul_le_mul_of_nonneg_left hqp (by positivity)
        _ = (‖a‖ ^ 3 * ‖q‖ ^ K₀) ^ K := by rw [pow_mul, pow_mul, ← mul_pow]
        _ ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_left₀ (by positivity) hKa3 K
    calc ‖a‖ ^ (3 * K) * ‖q‖ ^ (K * (3 * K + 1) / 2) * ‖∑' n : ℕ, lhsTerm q (a * q ^ K) n‖
        ≤ (1 / 2 : ℝ) ^ K * 2 :=
          mul_le_mul hpref hF_le (norm_nonneg _) (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ K := by ring
  have hsum_tend : Filter.Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, ch09GTerm q a k)
      Filter.atTop (nhds (∑' n : ℕ, ch09GTerm q a n)) :=
    hs_rhs.hasSum.tendsto_sum_nat
  have hrhs_tend : Filter.Tendsto
      (fun K : ℕ => (∑ k ∈ Finset.range K, ch09GTerm q a k) +
        a ^ (3 * K) * q ^ ((K * (3 * K + 1)) / 2) * (∑' n : ℕ, lhsTerm q (a * q ^ K) n))
      Filter.atTop (nhds (∑' n : ℕ, ch09GTerm q a n)) := by
    simpa using hsum_tend.add hrem_zero
  have hconst_tend : Filter.Tendsto
      (fun K : ℕ => (∑ k ∈ Finset.range K, ch09GTerm q a k) +
        a ^ (3 * K) * q ^ ((K * (3 * K + 1)) / 2) * (∑' n : ℕ, lhsTerm q (a * q ^ K) n))
      Filter.atTop (nhds (∑' n : ℕ, lhsTerm q a n)) :=
    tendsto_const_nhds.congr (fun K => tsum_lhs_iter hq hden K)
  exact tendsto_nhds_unique hconst_tend hrhs_tend
