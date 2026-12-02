-- Prove2me | solution 1 for SilverRateLB.eq_19_fixed_eta
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:39:51.767412+00:00
-- url     : https://prove2.me/submissions/406831e4-c326-4c37-93ba-6209b8928170
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4c.hex_54.Def_SilverRateLB_V
import Theorems.hex_5c.hex_43.Thm_SilverRateLB_eq_14_cost_bound
import Theorems.hex_c5.hex_e9.Thm_SilverRateLB_lemma_3_5

section
namespace SilverRateLB.Dev.Common
open SilverRateLB

lemma hAt_nonneg {H : List ℝ} (hH : ∀ h ∈ H, 0 ≤ h) (t : ℕ) : 0 ≤ hAt H t := by
  unfold hAt
  by_cases h : t - 1 < H.length
  · rw [List.getD_eq_getElem _ _ h]; exact hH _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]

lemma gapMass_nonneg {H : List ℝ} (hH : ∀ h ∈ H, 0 ≤ h) (T : Finset ℕ) (i : ℕ) :
    0 ≤ gapMass H T i :=
  Finset.sum_nonneg fun t _ => hAt_nonneg hH t

lemma tIdx_mem (H : List ℝ) (T : Finset ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ T.card) :
    tIdx H T i ∈ T := by
  unfold tIdx
  rw [if_neg (by omega)]
  have : i - 1 < (T.sort (· ≤ ·)).length := by simp [Finset.length_sort]; omega
  rw [List.getD_eq_getElem _ _ this]
  exact (Finset.mem_sort _).mp (List.getElem_mem this)

lemma ckptStep_gt {H : List ℝ} {T : Finset ℕ} (hT : IsAdmissible H T) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ T.card) : 2 < ckptStep H T i :=
  (hT _ (tIdx_mem H T h1 h2)).2.2

lemma ckptCost_nonneg {a c Λ : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) {H : List ℝ}
    (hH : ∀ h ∈ H, 0 ≤ h) {T : Finset ℕ} (hT : IsAdmissible H T) : 0 ≤ ckptCost a c Λ H T := by
  unfold ckptCost
  refine mul_nonneg (mul_nonneg hc.le (add_nonneg hΛ (gapMass_nonneg hH _ _)))
    (Finset.prod_nonneg fun i hi => ?_)
  rw [Finset.mem_Icc] at hi
  exact div_nonneg (mul_nonneg hc.le (add_nonneg ha (gapMass_nonneg hH _ _)))
    (sub_nonneg.2 (ckptStep_gt hT hi.1 hi.2).le)

lemma ckptCost_pos {a c Λ : ℝ} (hc : 0 < c) (ha : 0 < a) (hΛ : 0 < Λ) {H : List ℝ}
    (hH : ∀ h ∈ H, 0 ≤ h) {T : Finset ℕ} (hT : IsAdmissible H T) : 0 < ckptCost a c Λ H T := by
  unfold ckptCost
  refine mul_pos (mul_pos hc (add_pos_of_pos_of_nonneg hΛ (gapMass_nonneg hH _ _)))
    (Finset.prod_pos fun i hi => ?_)
  rw [Finset.mem_Icc] at hi
  exact div_pos (mul_pos hc (add_pos_of_pos_of_nonneg ha (gapMass_nonneg hH _ _)))
    (sub_pos.2 (ckptStep_gt hT hi.1 hi.2))

lemma exists_tight (a c Λ : ℝ) (H : List ℝ) :
    ∃ T, IsAdmissible H T ∧ ckptCost a c Λ H T = V a c Λ H := by
  classical
  obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_inf' (s := admissibleSets H)
    ⟨∅, by simp [admissibleSets, IsAdmissible]⟩ (ckptCost a c Λ H)
  refine ⟨T, ?_, h.symm⟩
  simp only [admissibleSets, Finset.mem_filter] at hT
  exact hT.2

lemma V_nonneg {a c Λ : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) {H : List ℝ}
    (hH : ∀ h ∈ H, 0 ≤ h) : 0 ≤ V a c Λ H := by
  obtain ⟨T, hT, h⟩ := exists_tight a c Λ H
  rw [← h]; exact ckptCost_nonneg hc ha hΛ hH hT

end SilverRateLB.Dev.Common
end

section
open scoped ENNReal

namespace SilverRateLB.Dev.E19
open SilverRateLB

lemma one_le_pSil : 1 ≤ pSil := by
  unfold pSil
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have : (1 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    simpa using this
  linarith

lemma pSil_le : pSil ≤ 7 / 5 := by
  unfold pSil
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h5 : (1 + Real.sqrt 2) ^ 5 ≤ ((2 : ℝ) ^ ((7 : ℝ) / 5)) ^ 5 := by
    have e : ((2 : ℝ) ^ ((7 : ℝ) / 5)) ^ 5 = 2 ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e]
    calc (1 + Real.sqrt 2) ^ 5 ≤ (5 / 2) ^ 5 := by
          apply pow_le_pow_left₀ (by positivity); linarith
      _ ≤ 2 ^ 7 := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h5

lemma aOf_ge (ε γ : ℝ) : 2 ≤ aOf ε γ := le_max_left _ _

theorem chk_eq_19_fixed_eta (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 10) (n : ℕ) (hn : 1 ≤ n)
    (H : List ℝ) (hlen : H.length = n) (hH : ∀ h ∈ H, 0 ≤ h) :
    ENNReal.ofReal (1 / (2 ^ (2 * (pSil + η) + 1) * aOf ((η / 16) ^ (pSil + η)) (η / 4)) *
        (n : ℝ) ^ (-(pSil + η))) ≤ worstCaseRate 1 H := by
  set p := pSil + η with hp
  set ε := (η / 16) ^ p with hε
  set γ := η / 4 with hγ
  set a := aOf ε γ with ha
  set c := cOf ε γ with hc
  have h1p : 1 ≤ p := by have := one_le_pSil; linarith
  have hpp : 0 < p := by linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hε1 : ε ≤ η / 16 := by
    rw [hε]
    calc (η / 16) ^ p ≤ (η / 16) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) h1p
      _ = η / 16 := Real.rpow_one _
  have hc1 : 1 < c := by
    rw [hc]; unfold cOf
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [sq_nonneg ε]
  have hcη : c ≤ 1 + η := by
    rw [hc]; unfold cOf
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg ε]
  have hc2 : c ≤ 2 := by linarith
  have hp1 : pSil + c - 1 ≤ p := by linarith
  have hp2 : p ≤ 3 / 2 := by have := pSil_le; linarith
  have hc0 : 0 < c := by linarith
  have ha2 : 2 ≤ a := aOf_ge ε γ
  have hapos : 0 < a := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (1 : ℝ) ≤ (n : ℝ) ^ p := Real.one_le_rpow hnR hpp.le
  set Λ := a * (n : ℝ) ^ p with hΛdef
  have hΛa : a ≤ Λ := by rw [hΛdef]; nlinarith
  obtain ⟨T, hT, hTV⟩ := Common.exists_tight a c Λ H
  have h14 := eq_14_cost_bound ε γ hε0 hγ0 H hH T hT Λ hΛa
  refine le_trans ?_ h14
  apply ENNReal.ofReal_le_ofReal
  -- bound V
  have hV0 : 0 ≤ V a c Λ H := Common.V_nonneg hc0 (by linarith) (by linarith) hH
  have h35 := lemma_3_5 a c p ha2 hc1 hc2 hp1 hp2 n Λ hΛa H hlen hH
  have hΛν : Λ ^ (1 / p) = a ^ (1 / p) * n := by
    rw [hΛdef, Real.mul_rpow hapos.le (by positivity), ← Real.rpow_mul (by positivity)]
    rw [mul_one_div_cancel hpp.ne', Real.rpow_one]
  rw [hΛν] at h35
  have hnν : (1 : ℝ) ≤ a ^ (1 / p) := Real.one_le_rpow (by linarith) (by positivity)
  have h35' : (V a c Λ H / c) ^ (1 / p) ≤ 2 * (a ^ (1 / p) * n) := by nlinarith [hnν]
  have hVc : V a c Λ H / c ≤ (2 * (a ^ (1 / p) * n)) ^ p := by
    have h0 : 0 ≤ V a c Λ H / c := by positivity
    have := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h35' hpp.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hpp.ne', Real.rpow_one] at this
  have hrhs : (2 * (a ^ (1 / p) * n)) ^ p = 2 ^ p * a * (n : ℝ) ^ p := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by linarith), one_div_mul_cancel hpp.ne', Real.rpow_one]
    ring
  rw [hrhs] at hVc
  have hVle : V a c Λ H ≤ c * (2 ^ p * a * (n : ℝ) ^ p) := by
    rw [div_le_iff₀ hc0] at hVc; linarith
  -- final inequality
  rw [← hTV] at hVle hV0
  set Q := ckptCost a c Λ H T with hQ
  have hnp0 : 0 < (n : ℝ) ^ p := by linarith
  have h2p : 0 < (2 : ℝ) ^ p := by positivity
  have hQ0 : 0 < Q := Common.ckptCost_pos hc0 hapos (by linarith) hH hT
  have hrw : (2 : ℝ) ^ (2 * p + 1) = (2 : ℝ) ^ p * 2 ^ p * 2 := by
    rw [show 2 * p + 1 = p + p + 1 by ring,
      Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hrw, Real.rpow_neg (by linarith)]
  set w := (2 : ℝ) ^ p
  set u := (n : ℝ) ^ p
  have hQ2 : Q ^ 2 ≤ (c * (w * a * u)) ^ 2 := by
    apply pow_le_pow_left₀ hQ0.le
    calc Q ≤ _ := hVle
      _ = c * (w * a * u) := by ring
  have hΛ1 : 0 ≤ Λ - 1 := by linarith
  have step1 : c ^ 2 * (Λ - 1) / (c * (w * a * u)) ^ 2 ≤ c ^ 2 * (Λ - 1) / Q ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hQ2
  refine le_trans ?_ step1
  have hu : 0 < u := hnp0
  rw [show 1 / (w * w * 2 * a) * u⁻¹ = 1 / (w * w * 2 * a * u) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hau : 2 ≤ a * u := by nlinarith
  have key : 0 ≤ c ^ 2 * w ^ 2 * a * u * (a * u - 2) := by
    have : 0 ≤ a * u - 2 := by linarith
    positivity
  have hΛ' : Λ = a * u := by rw [hΛdef]
  rw [hΛ']
  have e : c ^ 2 * (a * u - 1) * (w * w * 2 * a * u) - (c * (w * a * u)) ^ 2 =
      c ^ 2 * w ^ 2 * a * u * (a * u - 2) := by ring
  linarith

end SilverRateLB.Dev.E19
end
theorem solution : type_of% @SilverRateLB.Dev.E19.chk_eq_19_fixed_eta := @SilverRateLB.Dev.E19.chk_eq_19_fixed_eta
