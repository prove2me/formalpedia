-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_5_9_pow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-04T06:18:40.326601+00:00
-- url     : https://prove2.me/submissions/10061cc0-d48e-4f7a-9e42-6e6cb7b2b3ad

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_67.hex_c9.Def_SampQueryLB_WarmSLC_ErrorRecursion

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Params
  P2M.SampQueryLB.Lemma59
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Params ====================

section

/-!
# Asymptotics of the parameters

Zhou, Suzuki, arXiv:2611.05813, §4.1 and (61): `h = ⌊(log n)^{1/3}/32⌋`, `Q = 2^{h+1}`,
`P = Q^64`, `K = Q^74`. Everything is expressed through `t_n = (log n)^{1/3}`, which tends to
infinity: `exp(t/64) ≤ Q ≤ exp(t/32 + 1)` and `n^ε = exp(ε t³)`. Hence `h → ∞`, every fixed power
of `Q` is `n^{o(1)}`, so is `Q^{a(h+1)}`, and `Q` dominates every multiple of `log n`.
-/

open Filter
open scoped Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

noncomputable section

/-- `t_n = (log n)^{1/3}`. -/
def tt (n : ℕ) : ℝ := Real.log n ^ ((1 : ℝ) / 3)

lemma tt_nonneg (n : ℕ) : 0 ≤ tt n := Real.rpow_nonneg (Real.log_natCast_nonneg n) _

lemma tt_pow_three (n : ℕ) : tt n ^ 3 = Real.log n := by
  unfold tt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_natCast_nonneg n)]
  norm_num

lemma tendsto_tt : Tendsto tt atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma hh_eq (n : ℕ) : hh n = ⌊tt n / 32⌋₊ := rfl

lemma hh_le (n : ℕ) : (hh n : ℝ) ≤ tt n / 32 := by
  rw [hh_eq]
  exact Nat.floor_le (div_nonneg (tt_nonneg n) (by norm_num))

lemma lt_hh_add_one (n : ℕ) : tt n / 32 < (hh n : ℝ) + 1 := by
  rw [hh_eq]
  exact Nat.lt_floor_add_one _

lemma QQ_cast (n : ℕ) : (QQ n : ℝ) = 2 ^ (hh n + 1) := by simp [QQ]

lemma two_le_QQ (n : ℕ) : 2 ≤ QQ n := by
  unfold QQ
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (hh n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma QQ_pos (n : ℕ) : 0 < QQ n := lt_of_lt_of_le (by norm_num) (two_le_QQ n)

lemma hh_succ_le_QQ (n : ℕ) : hh n + 1 ≤ QQ n := by
  unfold QQ
  exact Nat.lt_two_pow_self.le

lemma two_pow_le_QQ {N n : ℕ} (h : N ≤ hh n) : 2 ^ (N + 1) ≤ QQ n := by
  unfold QQ
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

/-- `Q ≤ exp(t/32 + 1)`. -/
lemma QQ_le_exp (n : ℕ) : (QQ n : ℝ) ≤ Real.exp (tt n / 32 + 1) := by
  rw [QQ_cast]
  calc (2 : ℝ) ^ (hh n + 1) ≤ Real.exp 1 ^ (hh n + 1) :=
        pow_le_pow_left₀ (by norm_num) two_le_exp_one _
    _ = Real.exp (((hh n + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
    _ ≤ Real.exp (tt n / 32 + 1) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [hh_le n]

/-- `exp(t/64) ≤ Q`. -/
lemma exp_le_QQ (n : ℕ) : Real.exp (tt n / 64) ≤ QQ n := by
  rw [QQ_cast]
  calc Real.exp (tt n / 64) ≤ Real.exp (((hh n + 1 : ℕ) : ℝ) * (1 / 2)) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [lt_hh_add_one n]
    _ = Real.exp (1 / 2) ^ (hh n + 1) := Real.exp_nat_mul _ _
    _ ≤ 2 ^ (hh n + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _

/-- `n^ε = exp(ε t³)`. -/
lemma rpow_natCast_eq_exp {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    (n : ℝ) ^ ε = Real.exp (ε * tt n ^ 3) := by
  rw [tt_pow_three, Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm]

/-- `h → ∞`. -/
lemma eventually_le_hh (N : ℕ) : ∀ᶠ n in atTop, N ≤ hh n := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (32 * (N : ℝ))] with n hn
  rw [hh_eq]
  apply Nat.le_floor
  linarith

/-- Every fixed power of `Q` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ a ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (2 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 2 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ a ≤ Real.exp (tt n / 32 + 1) ^ a :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp ((a : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        have h1 : (a : ℝ) * (tt n / 32 + 1) ≤ 2 * a * tt n := by nlinarith
        have h2 : 2 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 2 * (a : ℝ) * tt n ≤ ε * tt n * tt n :=
          mul_le_mul_of_nonneg_right h2 (tt_nonneg n)
        have h4 : 0 ≤ ε * tt n ^ 2 * (tt n - 1) :=
          mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (sub_nonneg.2 ht1)
        nlinarith

/-- `Q^{a(h+1)}` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_hh_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (4 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 4 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hh1 : (hh n : ℝ) + 1 ≤ 2 * tt n := by linarith [hh_le n]
  have hh0 : (0 : ℝ) ≤ (hh n : ℝ) + 1 := by positivity
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ Real.exp (tt n / 32 + 1) ^ (a * (hh n + 1)) :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp (((a * (hh n + 1) : ℕ) : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        push_cast
        have h0 : tt n / 32 + 1 ≤ 2 * tt n := by linarith
        have h1 : (a : ℝ) * ((hh n : ℝ) + 1) * (tt n / 32 + 1) ≤ a * (2 * tt n) * (2 * tt n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh1 ha) h0 (by linarith)
            (by positivity)
        have h2 : 4 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 4 * (a : ℝ) * tt n ^ 2 ≤ ε * tt n * tt n ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        nlinarith

/-- `Q` dominates every multiple of `log n`. -/
lemma eventually_mul_log_le_QQ (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (QQ n : ℝ) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 0 (256 ^ 4 * C))] with n ht
  have ht0 : 0 ≤ tt n := tt_nonneg n
  have ht2 : 256 ^ 4 * C ≤ tt n := le_trans (le_max_right _ _) ht
  have h1 : tt n / 256 + 1 ≤ Real.exp (tt n / 256) := Real.add_one_le_exp _
  have h2 : (tt n / 256) ^ 4 ≤ Real.exp (tt n / 256) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h3 : Real.exp (tt n / 256) ^ 4 = Real.exp (tt n / 64) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := by
    have h5 : C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 :=
      mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; linarith)
        (by positivity)
    calc C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 := h5
      _ = (tt n / 256) ^ 4 := by ring
  rw [← tt_pow_three]
  calc C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := h4
    _ ≤ Real.exp (tt n / 64) := by rw [← h3]; exact h2
    _ ≤ QQ n := exp_le_QQ n

end

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Lemma59 ====================

section

/-!
# Lemma 5.9: parameter bounds

Zhou, Suzuki, arXiv:2611.05813, Lemma 5.9 (p. 45). With `ζ = e^{-Q²} n^{-300}`,
`r² = 1204 (Q+1)² (Q² + log n) / K`, `M = |𝒫| [Q (h+1) (d_n+1) + 1]`, `δ = (3/2) ζ M` and the
recursion `e_0 = ζ`, `e_i = ζ + 2Q (e_{i-1} + δ)` of the platform definition `eP`.
-/

open Filter
open scoped Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

noncomputable section

/-- `1204 (Q+1)² (Q² + L) < Q⁸` once `Q ≥ 16` and `9632 L ≤ Q`. -/
lemma rate_poly_lt {Q L : ℝ} (hQ : 16 ≤ Q) (hL : 0 ≤ L) (hQL : 9632 * L ≤ Q) :
    1204 * (Q + 1) ^ 2 * (Q ^ 2 + L) < Q ^ 8 := by
  have hQ0 : 0 < Q := by linarith
  have h1 : (Q + 1) ^ 2 ≤ 4 * Q ^ 2 := by nlinarith
  have h2 : (9632 : ℝ) ≤ Q ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hQ 4
    norm_num at h
    linarith
  have h5 : 9632 * Q ^ 2 ≤ Q ^ 2 * Q ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg Q)]
  have h6 : Q ≤ Q ^ 2 := by nlinarith
  have h3 : 4816 * (Q ^ 2 + L) < Q ^ 6 := by
    have h7 : Q ^ 6 = Q ^ 2 * Q ^ 4 := by ring
    have h8 : 0 < Q ^ 2 := by positivity
    linarith
  have h9 : 0 ≤ Q ^ 2 + L := by positivity
  calc 1204 * (Q + 1) ^ 2 * (Q ^ 2 + L) ≤ 1204 * (4 * Q ^ 2) * (Q ^ 2 + L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) h9
    _ = Q ^ 2 * (4816 * (Q ^ 2 + L)) := by ring
    _ < Q ^ 2 * Q ^ 6 := mul_lt_mul_of_pos_left h3 (by positivity)
    _ = Q ^ 8 := by ring

/-- `2 (Q+1) e^{-301 (Q² + L)} ≤ e^{-Q² - 300 L}`. -/
lemma two_mul_exp_le {Q L : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L) :
    2 * (Q + 1) * Real.exp (-(301 * (Q ^ 2 + L))) ≤ Real.exp (-(Q ^ 2) - 300 * L) := by
  have hA : 2 * (Q + 1) ≤ Real.exp (300 * Q ^ 2 + L) := by
    have h := Real.add_one_le_exp (300 * Q ^ 2 + L)
    nlinarith
  have hB : Real.exp (-(301 * (Q ^ 2 + L))) =
      Real.exp (-(300 * Q ^ 2 + L)) * Real.exp (-(Q ^ 2) - 300 * L) := by
    rw [← Real.exp_add]; congr 1; ring
  have hC : Real.exp (300 * Q ^ 2 + L) * Real.exp (-(300 * Q ^ 2 + L)) = 1 := by
    rw [← Real.exp_add]; simp
  have hD : 2 * (Q + 1) * Real.exp (-(300 * Q ^ 2 + L)) ≤ 1 :=
    calc 2 * (Q + 1) * Real.exp (-(300 * Q ^ 2 + L))
        ≤ Real.exp (300 * Q ^ 2 + L) * Real.exp (-(300 * Q ^ 2 + L)) :=
          mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
      _ = 1 := hC
  calc 2 * (Q + 1) * Real.exp (-(301 * (Q ^ 2 + L)))
      = (2 * (Q + 1) * Real.exp (-(300 * Q ^ 2 + L))) * Real.exp (-(Q ^ 2) - 300 * L) := by
        rw [hB]; ring
    _ ≤ 1 * Real.exp (-(Q ^ 2) - 300 * L) :=
        mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
    _ = _ := one_mul _

/-- `e^{-Q² - 300 L} < 1/2`. -/
lemma exp_neg_lt_half {Q L : ℝ} (hQ : 2 ≤ Q) (hL : 0 ≤ L) :
    Real.exp (-(Q ^ 2) - 300 * L) < 1 / 2 := by
  have h5 : (5 : ℝ) ≤ Real.exp (Q ^ 2 + 300 * L) := by
    have h := Real.add_one_le_exp (Q ^ 2 + 300 * L)
    nlinarith
  calc Real.exp (-(Q ^ 2) - 300 * L) = (Real.exp (Q ^ 2 + 300 * L))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
    _ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h5
    _ < 1 / 2 := by norm_num

/-- The recursion of `ePow` solved: `e_i ≤ (ζ + 2^Q δ) (2^Q+1)^i`. -/
lemma ePow_le (n : ℕ) (hζ : 0 ≤ zetaP n) (hδ : 0 ≤ deltaP n) (i : ℕ) :
    ePow n i ≤ (zetaP n + (2 : ℝ) ^ QQ n * deltaP n) * ((2 : ℝ) ^ QQ n + 1) ^ i := by
  have hQ : (0 : ℝ) ≤ (2 : ℝ) ^ QQ n := by positivity
  have hQδ : 0 ≤ (2 : ℝ) ^ QQ n * deltaP n := mul_nonneg hQ hδ
  have hb : 0 ≤ zetaP n + (2 : ℝ) ^ QQ n * deltaP n := by linarith
  induction i with
  | zero =>
    simp only [ePow, pow_zero, mul_one]
    linarith
  | succ i ih =>
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ QQ n + 1) ^ i := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_left ih hQ
    have h3 := mul_le_mul_of_nonneg_left h1 hb
    calc ePow n (i + 1) = (2 : ℝ) ^ QQ n * ePow n i + (zetaP n + (2 : ℝ) ^ QQ n * deltaP n) := by
          simp only [ePow]; ring
      _ ≤ (2 : ℝ) ^ QQ n * ((zetaP n + (2 : ℝ) ^ QQ n * deltaP n) * ((2 : ℝ) ^ QQ n + 1) ^ i) +
            (zetaP n + (2 : ℝ) ^ QQ n * deltaP n) * ((2 : ℝ) ^ QQ n + 1) ^ i := by linarith
      _ = (zetaP n + (2 : ℝ) ^ QQ n * deltaP n) * ((2 : ℝ) ^ QQ n + 1) ^ (i + 1) := by ring

/-- `M ≤ n²` from `Q ≥ 16`, `h + 1 ≤ Q` and `Q^68 ≤ n`. -/
lemma MP_le_sq {n : ℕ} (hn : 1 ≤ n) (hq : 16 ≤ QQ n) (hQ68 : QQ n ^ 68 ≤ n) : MP n ≤ n ^ 2 := by
  have hm : hh n + 1 ≤ QQ n := hh_succ_le_QQ n
  have hc : (degs n).card ≤ 2 * QQ n ^ 64 := by
    have h1 : (degs n).card ≤ PP n + 1 := by
      unfold degs
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : 1 ≤ QQ n ^ 64 := Nat.one_le_pow _ _ (by omega)
    have h3 : PP n = QQ n ^ 64 := rfl
    omega
  have hqn : 1 ≤ QQ n * n := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hd : dn n + 1 ≤ 2 * QQ n * n := by
    have h1 : dn n = (hh n + 1) * n := rfl
    have h2 : (hh n + 1) * n ≤ QQ n * n := Nat.mul_le_mul_right n hm
    rw [h1]; linarith
  have hq3 : 1 ≤ QQ n ^ 3 * n := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hB : QQ n * (hh n + 1) * (dn n + 1) + 1 ≤ 3 * QQ n ^ 3 * n := by
    have h1 : QQ n * (hh n + 1) * (dn n + 1) ≤ QQ n * QQ n * (2 * QQ n * n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hd
    have h2 : QQ n * QQ n * (2 * QQ n * n) = 2 * (QQ n ^ 3 * n) := by ring
    linarith
  have h6 : 6 * QQ n ^ 67 ≤ QQ n ^ 68 := by
    have h1 : QQ n ^ 68 = QQ n * QQ n ^ 67 := by ring
    rw [h1]
    exact Nat.mul_le_mul_right _ (by omega)
  calc MP n = (degs n).card * (QQ n * (hh n + 1) * (dn n + 1) + 1) := rfl
    _ ≤ 2 * QQ n ^ 64 * (3 * QQ n ^ 3 * n) := Nat.mul_le_mul hc hB
    _ = 6 * QQ n ^ 67 * n := by ring
    _ ≤ QQ n ^ 68 * n := Nat.mul_le_mul_right n h6
    _ ≤ n * n := Nat.mul_le_mul_right n hQ68
    _ = n ^ 2 := by ring

/-- **Lemma 5.9.** -/
theorem lemma_5_9_main :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      (2 * (QQ n + 1) ^ 2 ≤ KK n ∧
        2 * ((QQ n : ℝ) + 1) *
            Real.exp (-((KK n : ℝ) * rP n ^ 2 / (4 * ((QQ n : ℝ) + 1) ^ 2))) ≤
          zetaP n ∧ zetaP n < 1 / 2) ∧
      (QQ n : ℝ) * rP n < (PP n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (MP n ≤ n ^ 2 ∧ ePow n (hh n) ≤ ((n : ℝ) ^ 10)⁻¹) := by
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 1, eventually_le_hh 3, eventually_mul_log_le_QQ 9632,
    eventually_QQ_pow_le 68 one_pos, eventually_QQ_pow_hh_le 2 one_pos]
    with n hn hh3 hlog hQ68 hQh
  have hq16 : 16 ≤ QQ n := by
    have h := two_pow_le_QQ hh3
    norm_num at h
    exact h
  have hQ16 : (16 : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast hq16
  have hQpos : (0 : ℝ) < (QQ n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hKc : (KK n : ℝ) = (QQ n : ℝ) ^ 74 := by simp [KK]
  have hPc : (PP n : ℝ) = (QQ n : ℝ) ^ 64 := by simp [PP]
  rw [Real.rpow_one] at hQ68 hQh
  have hQ68' : QQ n ^ 68 ≤ n := by exact_mod_cast hQ68
  have hQn : (QQ n : ℝ) ≤ n :=
    le_trans (le_self_pow₀ (by linarith) (by norm_num)) hQ68
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := le_trans hQ16 hQn
  -- `r² = 1204 (Q+1)² (Q² + log n) / K`
  have hX : rP n ^ 2 =
      1204 * ((QQ n : ℝ) + 1) ^ 2 * ((QQ n : ℝ) ^ 2 + Real.log n) / (QQ n : ℝ) ^ 74 := by
    unfold rP
    rw [Real.sq_sqrt (by positivity), hKc]
  have hexpo : (KK n : ℝ) * rP n ^ 2 / (4 * ((QQ n : ℝ) + 1) ^ 2) =
      301 * ((QQ n : ℝ) ^ 2 + Real.log n) := by
    have hK0 : (QQ n : ℝ) ^ 74 ≠ 0 := by positivity
    have hq1 : 4 * ((QQ n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    rw [hX, hKc, div_eq_iff hq1, mul_comm ((QQ n : ℝ) ^ 74), div_mul_cancel₀ _ hK0]
    ring
  have hn300 : ((n : ℝ) ^ 300)⁻¹ = Real.exp (-(300 * Real.log n)) := by
    rw [Real.exp_neg, show (300 : ℝ) * Real.log n = ((300 : ℕ) : ℝ) * Real.log n by norm_num,
      Real.exp_nat_mul, Real.exp_log hnpos]
  have hζ : zetaP n = Real.exp (-((QQ n : ℝ) ^ 2) - 300 * Real.log n) := by
    unfold zetaP
    rw [hn300, ← Real.exp_add, sub_eq_add_neg]
  have hζ0 : 0 ≤ zetaP n := by rw [hζ]; exact (Real.exp_pos _).le
  have hζle : zetaP n ≤ ((n : ℝ) ^ 300)⁻¹ := by
    unfold zetaP
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by nlinarith))
  have hM : MP n ≤ n ^ 2 := MP_le_sq hn hq16 hQ68'
  have hMr : (MP n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hM
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hM, ?_⟩
  · -- `K ≥ 2 (Q+1)²`
    have h3 : 8 ≤ QQ n ^ 3 := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ QQ n ^ 3 := Nat.pow_le_pow_left (two_le_QQ n) 3
    have h4 : 2 * (QQ n + 1) ^ 2 ≤ 8 * QQ n ^ 2 := by nlinarith [two_le_QQ n]
    calc 2 * (QQ n + 1) ^ 2 ≤ 8 * QQ n ^ 2 := h4
      _ ≤ QQ n ^ 3 * QQ n ^ 2 := Nat.mul_le_mul_right _ h3
      _ = QQ n ^ 5 := by ring
      _ ≤ QQ n ^ 74 := Nat.pow_le_pow_right (QQ_pos n) (by norm_num)
  · rw [hexpo, hζ]
    exact two_mul_exp_le (by linarith) hL
  · rw [hζ]
    exact exp_neg_lt_half (by linarith) hL
  · -- `Q r < P^{-1/2}`
    have hP : (PP n : ℝ) ^ (-(1 / 2 : ℝ)) = ((QQ n : ℝ) ^ 32)⁻¹ := by
      rw [hPc, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        show (QQ n : ℝ) ^ 64 = ((QQ n : ℝ) ^ 32) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hr : rP n < ((QQ n : ℝ) ^ 33)⁻¹ := by
      have hr0 : 0 ≤ rP n := by unfold rP; exact Real.sqrt_nonneg _
      have h33 : 0 < ((QQ n : ℝ) ^ 33)⁻¹ := by positivity
      have hlt : rP n ^ 2 < (((QQ n : ℝ) ^ 33)⁻¹) ^ 2 := by
        rw [hX, div_lt_iff₀ (by positivity)]
        have e : (((QQ n : ℝ) ^ 33)⁻¹) ^ 2 * (QQ n : ℝ) ^ 74 = (QQ n : ℝ) ^ 8 := by
          rw [inv_pow, inv_mul_eq_div, div_eq_iff (by positivity)]
          ring
        rw [e]
        exact rate_poly_lt hQ16 hL hlog
      exact lt_of_pow_lt_pow_left₀ 2 h33.le hlt
    rw [hP]
    calc (QQ n : ℝ) * rP n < (QQ n : ℝ) * ((QQ n : ℝ) ^ 33)⁻¹ :=
          mul_lt_mul_of_pos_left hr hQpos
      _ = ((QQ n : ℝ) ^ 32)⁻¹ := by
          rw [show (QQ n : ℝ) ^ 33 = (QQ n : ℝ) * (QQ n : ℝ) ^ 32 by ring, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ hQpos.ne', one_mul]
  · -- `e_h ≤ n^{-10}`
    have hδ0 : 0 ≤ deltaP n := by unfold deltaP; positivity
    have h1 := ePow_le n hζ0 hδ0 (hh n)
    have ha1 : (1 : ℝ) ≤ (2 : ℝ) ^ QQ n := one_le_pow₀ (by norm_num)
    have ha0 : (0 : ℝ) < (2 : ℝ) ^ QQ n := by positivity
    have hM0 : (0 : ℝ) ≤ (MP n : ℝ) := Nat.cast_nonneg _
    -- the exponent: `Q + (Q+1) h ≤ Q²`, from `2 (h+1) ≤ Q = 2^{h+1}`
    have hk : hh n + 1 ≤ 2 ^ hh n := Nat.lt_two_pow_self
    have hQe : QQ n = 2 * 2 ^ hh n := by simp [QQ, pow_succ, mul_comm]
    have hN : QQ n + (QQ n + 1) * hh n ≤ QQ n ^ 2 := by nlinarith
    have hpow : (2 : ℝ) ^ QQ n * ((2 : ℝ) ^ QQ n + 1) ^ hh n ≤ Real.exp ((QQ n : ℝ) ^ 2) := by
      have hstep : (2 : ℝ) ^ QQ n + 1 ≤ (2 : ℝ) ^ (QQ n + 1) := by
        rw [pow_succ]; linarith
      calc (2 : ℝ) ^ QQ n * ((2 : ℝ) ^ QQ n + 1) ^ hh n
          ≤ (2 : ℝ) ^ QQ n * ((2 : ℝ) ^ (QQ n + 1)) ^ hh n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep _) ha0.le
        _ = (2 : ℝ) ^ (QQ n + (QQ n + 1) * hh n) := by rw [← pow_mul, ← pow_add]
        _ ≤ (2 : ℝ) ^ (QQ n ^ 2) := pow_le_pow_right₀ (by norm_num) hN
        _ ≤ Real.exp 1 ^ (QQ n ^ 2) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
        _ = Real.exp ((QQ n : ℝ) ^ 2) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hb : zetaP n + (2 : ℝ) ^ QQ n * deltaP n ≤
        zetaP n * ((2 : ℝ) ^ QQ n * (1 + 3 / 2 * (n : ℝ) ^ 2)) := by
      have e : zetaP n + (2 : ℝ) ^ QQ n * deltaP n =
          zetaP n * (1 + (2 : ℝ) ^ QQ n * (3 / 2 * (MP n : ℝ))) := by unfold deltaP; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hζ0
      have h2 : (2 : ℝ) ^ QQ n * (3 / 2 * (MP n : ℝ)) ≤ (2 : ℝ) ^ QQ n * (3 / 2 * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) ha0.le
      linarith
    have hcancel : zetaP n * Real.exp ((QQ n : ℝ) ^ 2) = ((n : ℝ) ^ 300)⁻¹ := by
      unfold zetaP
      rw [mul_right_comm, ← Real.exp_add]
      simp
    have h300 : (0 : ℝ) < (n : ℝ) ^ 300 := by positivity
    have h10 : (0 : ℝ) < (n : ℝ) ^ 10 := by positivity
    have hfin : (1 + 3 / 2 * (n : ℝ) ^ 2) * (n : ℝ) ^ 10 ≤ (n : ℝ) ^ 300 := by
      have h6 : 1 + 3 / 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        have h7 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
        nlinarith
      calc (1 + 3 / 2 * (n : ℝ) ^ 2) * (n : ℝ) ^ 10
          ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 10 := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = (n : ℝ) ^ 13 := by ring
        _ ≤ (n : ℝ) ^ 300 := pow_le_pow_right₀ hn1 (by norm_num)
    calc ePow n (hh n)
        ≤ (zetaP n + (2 : ℝ) ^ QQ n * deltaP n) * ((2 : ℝ) ^ QQ n + 1) ^ hh n := h1
      _ ≤ zetaP n * ((2 : ℝ) ^ QQ n * (1 + 3 / 2 * (n : ℝ) ^ 2)) * ((2 : ℝ) ^ QQ n + 1) ^ hh n :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = zetaP n * ((2 : ℝ) ^ QQ n * ((2 : ℝ) ^ QQ n + 1) ^ hh n) * (1 + 3 / 2 * (n : ℝ) ^ 2) := by
          ring
      _ ≤ zetaP n * Real.exp ((QQ n : ℝ) ^ 2) * (1 + 3 / 2 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hζ0) (by positivity)
      _ = ((n : ℝ) ^ 300)⁻¹ * (1 + 3 / 2 * (n : ℝ) ^ 2) := by rw [hcancel]
      _ ≤ ((n : ℝ) ^ 10)⁻¹ := by
          rw [← div_eq_inv_mul, div_le_iff₀ h300, inv_mul_eq_div, le_div_iff₀ h10]
          linarith

end

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
open SampQueryLB.WarmSLC

theorem solution :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      (2 * (QQ n + 1) ^ 2 ≤ KK n ∧
        2 * ((QQ n : ℝ) + 1) * Real.exp (-((KK n : ℝ) * rP n ^ 2 / (4 * ((QQ n : ℝ) + 1) ^ 2))) ≤
          zetaP n ∧ zetaP n < 1 / 2) ∧
      (QQ n : ℝ) * rP n < (PP n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (MP n ≤ n ^ 2 ∧ ePow n (hh n) ≤ ((n : ℝ) ^ 10)⁻¹) :=
  SampQueryLB.Dev.lemma_5_9_main

end
