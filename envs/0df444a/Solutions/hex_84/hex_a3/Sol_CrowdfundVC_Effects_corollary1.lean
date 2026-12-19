-- Prove2me | solution 1 for CrowdfundVC.Effects.corollary1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:45:52.027635+00:00
-- url     : https://prove2.me/submissions/a92c3fe9-58fb-464c-acfa-6e48e7b4ccd9

import Mathlib
import Definitions.hex_ed.hex_db.Def_CrowdfundVC_Effects_Model

open CrowdfundVC.Effects in
theorem solution (P : Params)
    (hRf0 : 0 ≤ P.Rf) (hRfR0 : P.Rf < P.R0) (hR0Rs : P.R0 < P.Rs) (hK0 : 0 < P.K)
    (hKR0 : P.K < P.R0) (hρ0 : 0 ≤ P.ρ) (hρ1 : P.ρ ≤ 1) (hβ0 : 0 ≤ P.β) (hβ1 : P.β ≤ 1)
    (hp2 : 0 ≤ P.p2) (hp12 : P.p2 ≤ P.p1) (hp1 : P.p1 ≤ 1) (hpa0 : 0 ≤ P.pa) (hpa1 : P.pa ≤ 1)
    (hI : P.R0 ≤ e1S P) :
    P.R0 / e1S P ≤ alpha0 P := by
  have hR0 : 0 < P.R0 := by linarith
  -- posterior of VC1
  set d1 := 2 * P.ρ * P.p1 + 1 - P.ρ with hd1
  set d2 := 2 * P.ρ * P.p2 + 1 - P.ρ with hd2
  set x := postS P P.p1 with hx
  set y := postS P P.p2 with hy
  have hxdef : x = (1 + P.ρ) * P.p1 / d1 := rfl
  have hydef : y = (1 + P.ρ) * P.p2 / d2 := rfl
  have he1S : e1S P = x * P.Rs + (1 - x) * P.Rf := rfl
  have he2S : e2S P = y * P.Rs + (1 - y) * P.Rf := rfl
  have he1 : e1 P = P.p1 * P.Rs + (1 - P.p1) * P.Rf := rfl
  have hpS : probS P P.p1 = d1 / 2 := by simp only [probS, hd1]; ring
  have hd2nn : 0 ≤ d2 := by nlinarith
  have hd1pos : 0 < d1 := by
    rcases (show 0 ≤ d1 by nlinarith).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x = 0 := by rw [hxdef, ← h, div_zero]
      rw [he1S, this] at hI; linarith
  have hp1' : 0 ≤ P.p1 := le_trans hp2 hp12
  have hxd : x * d1 = (1 + P.ρ) * P.p1 := by rw [hxdef]; field_simp
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hxp : P.p1 ≤ x := by
    have : P.p1 * d1 ≤ x * d1 := by
      rw [hxd, hd1]
      have := mul_nonneg (mul_nonneg hρ0 hp1') (sub_nonneg.mpr hp1)
      nlinarith
    exact le_of_mul_le_mul_right this hd1pos
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hyx : y ≤ x := by
    rcases hd2nn.lt_or_eq with h | h
    · rw [hydef, hxdef, div_le_div_iff₀ h hd1pos]
      have e : (1 + P.ρ) * P.p2 * d1 - (1 + P.ρ) * P.p1 * d2 = (1 + P.ρ) * (1 - P.ρ) * (P.p2 - P.p1) := by
        rw [hd1, hd2]; ring
      have : (1 + P.ρ) * (1 - P.ρ) * (P.p2 - P.p1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
      linarith
    · rw [hydef, ← h, div_zero]; exact hx0
  have hRsRf : 0 < P.Rs - P.Rf := by linarith
  have h_e1_le : e1 P ≤ e1S P := by
    rw [he1, he1S]
    have := mul_le_mul_of_nonneg_right hxp hRsRf.le
    linarith
  have h_e2_nn : 0 ≤ e2S P := by
    rw [he2S]
    have := mul_nonneg hy0 hRsRf.le
    linarith
  have h_e2_le : e2S P ≤ e1S P := by
    rw [he2S, he1S]
    have := mul_le_mul_of_nonneg_right hyx hRsRf.le
    linarith
  have hpSpos : 0 < probS P P.p1 := by rw [hpS]; linarith
  have hc : (P.R0 - P.K) / P.R0 * P.R0 = P.R0 - P.K := by field_simp
  have hc1 : (P.R0 - P.K) / P.R0 < 1 := by rw [div_lt_one hR0]; linarith
  have hc0 : 0 < (P.R0 - P.K) / P.R0 := div_pos (by linarith) hR0
  -- e1 - pS * e1S ≥ 0
  have hkey : 0 ≤ e1 P - probS P P.p1 * e1S P := by
    rw [hpS, he1, he1S]
    have : d1 / 2 * (x * P.Rs + (1 - x) * P.Rf) = d1 / 2 * P.Rf + (1 + P.ρ) * P.p1 / 2 * (P.Rs - P.Rf) := by
      linear_combination (P.Rs - P.Rf) / 2 * hxd
    rw [this, hd1]
    have e : P.p1 * P.Rs + (1 - P.p1) * P.Rf -
        ((2 * P.ρ * P.p1 + 1 - P.ρ) / 2 * P.Rf + (1 + P.ρ) * P.p1 / 2 * (P.Rs - P.Rf)) =
        P.Rf * ((1 - P.ρ) + 2 * P.ρ * (1 - P.p1)) / 2 + (P.Rs - P.Rf) * P.p1 * (1 - P.ρ) / 2 := by ring
    have h1 : 0 ≤ P.Rf * ((1 - P.ρ) + 2 * P.ρ * (1 - P.p1)) / 2 := by
      have : 0 ≤ (1 - P.ρ) + 2 * P.ρ * (1 - P.p1) := by
        have := mul_nonneg hρ0 (sub_nonneg.mpr hp1); linarith
      positivity
    have h2 : 0 ≤ (P.Rs - P.Rf) * P.p1 * (1 - P.ρ) / 2 := by
      have := mul_nonneg (mul_nonneg hRsRf.le hp1') (sub_nonneg.mpr hρ1); linarith
    linarith
  have hpe : 0 < probS P P.p1 * e1S P := mul_pos hpSpos (by linarith)
  have hD2 : 0 < e1 P - probS P P.p1 * e1S P * ((P.R0 - P.K) / P.R0) := by
    have := mul_pos hpe (sub_pos.mpr hc1)
    have e : e1 P - probS P P.p1 * e1S P * ((P.R0 - P.K) / P.R0) =
      (e1 P - probS P P.p1 * e1S P) + probS P P.p1 * e1S P * (1 - (P.R0 - P.K) / P.R0) := by ring
    linarith
  have hD1pos : 0 < e1 P - probS P P.p1 * ((P.R0 - P.K) / P.R0) * (e1S P - e2S P) := by
    have := mul_nonneg (mul_nonneg hpSpos.le hc0.le) h_e2_nn
    have e : e1 P - probS P P.p1 * ((P.R0 - P.K) / P.R0) * (e1S P - e2S P) =
      (e1 P - probS P P.p1 * e1S P * ((P.R0 - P.K) / P.R0)) + probS P P.p1 * ((P.R0 - P.K) / P.R0) * e2S P := by ring
    linarith
  have hD1le : e1 P - probS P P.p1 * ((P.R0 - P.K) / P.R0) * (e1S P - e2S P) ≤ e1S P := by
    have := mul_nonneg (mul_nonneg hpSpos.le hc0.le) (sub_nonneg.mpr h_e2_le)
    linarith
  have hT1 : P.R0 / e1S P ≤ T1 P := by
    unfold T1
    exact div_le_div_of_nonneg_left hR0.le hD1pos hD1le
  have hT2 : P.R0 / e1S P ≤ T2 P := by
    unfold T2
    rw [div_le_div_iff₀ (by linarith) hD2]
    have : P.R0 * (e1 P - probS P P.p1 * e1S P * ((P.R0 - P.K) / P.R0)) =
        P.R0 * e1 P - probS P P.p1 * e1S P * (P.R0 - P.K) := by
      have hc' : P.R0 * ((P.R0 - P.K) / P.R0) = P.R0 - P.K := by field_simp
      linear_combination (-(probS P P.p1 * e1S P)) * hc'
    rw [this]
    have := mul_le_mul_of_nonneg_left h_e1_le hR0.le
    nlinarith
  rw [show alpha0 P = if e2S P ≤ P.R0 / T2 P then T2 P else T1 P from rfl]
  split_ifs
  · exact hT2
  · exact hT1
