-- Prove2me | solution 1 for RenyiNonaddAllP.proposition_VI_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:05:05.746551+00:00
-- url     : https://prove2.me/submissions/437bb7fc-f974-495f-9756-7851681a9db0

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate
import Theorems.hex_50.hex_49.Thm_RenyiNonaddAllP_lemma_C_1
import Theorems.hex_27.hex_78.Thm_RenyiNonaddAllP_lemma_C_2

open RenyiNonaddAllP

namespace VI1Aux

lemma log_one_sub_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have habs : |x| = x := abs_of_nonneg hx0
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [habs]; exact hx) n
  rw [habs] at h
  constructor
  · have := (abs_le.mp h).1; linarith
  · have := (abs_le.mp h).2; linarith

lemma logOneMinusL_le : Real.log (1 - 162513 / 1000000) ≤ -0.1773495377 := by
  have h := (log_one_sub_bounds (162513 / 1000000) (by norm_num) (by norm_num) 14).2
  have h2 : -(∑ i ∈ Finset.range 14, (162513 / 1000000 : ℝ) ^ (i + 1) / (i + 1)) +
      (162513 / 1000000 : ℝ) ^ (14 + 1) / (1 - 162513 / 1000000) ≤ -0.1773495377 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  linarith

lemma logL_le : Real.log (162513 / 1000000) ≤ -1.8169972796 := by
  have e : Real.log (162513 / 1000000) = -Real.log (1 - 37513 / 162513) - 3 * Real.log 2 := by
    rw [show (162513 / 1000000 : ℝ) = (1 - 37513 / 162513)⁻¹ / 2 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_inv, Real.log_pow]
    push_cast; ring
  have h := (log_one_sub_bounds (37513 / 162513) (by norm_num) (by norm_num) 20).1
  have h2 : (-0.2624442613 : ℝ) ≤ -(∑ i ∈ Finset.range 20, (37513 / 162513 : ℝ) ^ (i + 1) / (i + 1)) -
      (37513 / 162513 : ℝ) ^ (20 + 1) / (1 - 37513 / 162513) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have h3 := Real.log_two_gt_d9
  rw [e]; linarith

lemma log181_ge : (5.1984970291 : ℝ) ≤ Real.log 181 := by
  have e : Real.log 181 = 8 * Real.log 2 + Real.log (1 - 75 / 256) := by
    rw [show (181 : ℝ) = 2 ^ 8 * (1 - 75 / 256) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have h := (log_one_sub_bounds (75 / 256) (by norm_num) (by norm_num) 20).1
  have h2 : (-0.3466804133 : ℝ) ≤ -(∑ i ∈ Finset.range 20, (75 / 256 : ℝ) ^ (i + 1) / (i + 1)) -
      (75 / 256 : ℝ) ^ (20 + 1) / (1 - 75 / 256) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have h3 := Real.log_two_gt_d9
  rw [e]; linarith

lemma logAlpha_ge : (-2.190897968 : ℝ) ≤ Real.log (27429156101413 / 245305532790136) := by
  have hle : (1 - 10546963081 / 100000000000 : ℝ) / 2 ^ 3 ≤ 27429156101413 / 245305532790136 := by
    norm_num
  have h0 : (0 : ℝ) < (1 - 10546963081 / 100000000000 : ℝ) / 2 ^ 3 := by norm_num
  have hl := Real.log_le_log h0 hle
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hl
  have h := (log_one_sub_bounds (10546963081 / 100000000000) (by norm_num) (by norm_num) 14).1
  have h2 : (-0.1114564256 : ℝ) ≤
      -(∑ i ∈ Finset.range 14, (10546963081 / 100000000000 : ℝ) ^ (i + 1) / (i + 1)) -
      (10546963081 / 100000000000 : ℝ) ^ (14 + 1) / (1 - 10546963081 / 100000000000) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have h3 := Real.log_two_lt_d9
  push_cast at hl
  linarith

lemma logBeta_ge : (-10.5265598714 : ℝ) ≤ Real.log (6577797201 / 245305532790136) := by
  have hle : (1 - 121335518891 / 1000000000000 : ℝ) / 2 ^ 15 ≤ 6577797201 / 245305532790136 := by
    norm_num
  have h0 : (0 : ℝ) < (1 - 121335518891 / 1000000000000 : ℝ) / 2 ^ 15 := by norm_num
  have hl := Real.log_le_log h0 hle
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hl
  have h := (log_one_sub_bounds (121335518891 / 1000000000000) (by norm_num) (by norm_num) 14).1
  have h2 : (-0.1293521594 : ℝ) ≤
      -(∑ i ∈ Finset.range 14, (121335518891 / 1000000000000 : ℝ) ^ (i + 1) / (i + 1)) -
      (121335518891 / 1000000000000 : ℝ) ^ (14 + 1) / (1 - 121335518891 / 1000000000000) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have h3 := Real.log_two_lt_d9
  push_cast at hl
  linarith

lemma alpha_eq : alphaB 182 (27 / 100000) = 27429156101413 / 245305532790136 := by
  unfold alphaB betaB rkt; norm_num

lemma beta_eq : betaB 182 (27 / 100000) = 6577797201 / 245305532790136 := by
  unfold betaB rkt; norm_num

lemma S_le : renyiM 1 (lamBell 182 (27 / 100000)) ≤ 9.5944970315 := by
  unfold renyiM lamBell
  rw [if_pos rfl, Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate,
    Multiset.sum_replicate, alpha_eq, beta_eq]
  simp only [Real.negMulLog, nsmul_eq_mul]
  have ha := logAlpha_ge
  have hb := logBeta_ge
  norm_num
  nlinarith [ha, hb]

lemma hk_ge : (4.7974872925 : ℝ) ≤ hk 182 (162513 / 1000000) := by
  unfold hk
  have e : Real.log ((1 - 162513 / 1000000) / (((182 : ℕ) : ℝ) - 1)) =
      Real.log (1 - 162513 / 1000000) - Real.log 181 := by
    rw [Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [e]
  have h1 := logL_le
  have h2 := logOneMinusL_le
  have h3 := log181_ge
  nlinarith [h1, h2, h3]

lemma sq_sqrt_add_sqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b) := by
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]

lemma ubar_lt : ubar 182 (27 / 100000) < 1 / 4 := by
  unfold ubar
  refine lt_of_le_of_lt (sq_sqrt_add_sqrt_le _ _ (by norm_num) (by norm_num)) (by norm_num)

lemma sqrt_le_of (X r : ℝ) (hr : 0 ≤ r) (h : X ≤ r ^ 2) : Real.sqrt X ≤ r := by
  calc Real.sqrt X ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt h
    _ = r := Real.sqrt_sq hr

lemma Ukt_le : Ukt 182 (27 / 100000) (162513 / 1000000) (2077 / 2000) ≤ 0 := by
  unfold Ukt qt
  have e1 := sqrt_le_of ((1 - 162513 / 1000000) ^ 2 - 2 * (1 - 162513 / 1000000) * (2077 / 2000) *
      (1 - 2 * (27 / 100000)) + (2077 / 2000) ^ 2) (127085009132759 / 625000000000000)
      (by norm_num) (by norm_num)
  have e2 := sqrt_le_of ((-(162513 / 1000000)) ^ 2 - 2 * (-(162513 / 1000000)) * (2077 / 2000) *
      (1 - 2 * (27 / 100000)) + (2077 / 2000) ^ 2) (12009371152722611 / 10000000000000000)
      (by norm_num) (by norm_num)
  norm_num at e1 e2 ⊢
  linarith

end VI1Aux

open VI1Aux

theorem solution :
    2 * minK 1 182 (27 / 100000) - renyiM 1 (lamBell 182 (27 / 100000)) > 477 / 10 ^ 6 ∧
      khigh 1 ≤ 182 := by
  obtain ⟨-, hmin, hmono⟩ := lemma_C_1 182 (by norm_num) (27 / 100000) (by norm_num) (by norm_num)
    ubar_lt
  obtain ⟨hLs, -⟩ := lemma_C_2 182 (by norm_num) (27 / 100000) (by norm_num) (by norm_num)
    (162513 / 1000000) (2077 / 2000) (by norm_num) (by norm_num) (by norm_num) Ukt_le
  have h1 : hk 182 (162513 / 1000000) ≤ minK 1 182 (27 / 100000) := by
    rw [hmin]; exact hmono _ hLs (by norm_num)
  have h2 := hk_ge
  have h3 := S_le
  have main : 2 * minK 1 182 (27 / 100000) - renyiM 1 (lamBell 182 (27 / 100000)) >
      477 / 10 ^ 6 := by
    norm_num; linarith
  refine ⟨main, ?_⟩
  unfold khigh
  apply sInf_le
  refine ⟨182, ⟨by norm_num, 27 / 100000, by norm_num, by norm_num, by linarith⟩, rfl⟩
