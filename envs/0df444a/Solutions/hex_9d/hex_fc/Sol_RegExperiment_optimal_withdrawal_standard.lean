-- Prove2me | solution 1 for RegExperiment.optimal_withdrawal_standard
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:59:59.214686+00:00
-- url     : https://prove2.me/submissions/0e579957-b9e9-49ca-8503-61f6f925390a

import Mathlib
import Definitions.hex_6c.hex_0f.Def_RegExperiment_Model

open RegExperiment

lemma regexp_roots (P : Params) : r1 P < 0 ∧ 1 ≤ r2 P ∧ r1 P + r2 P = 1 := by
  have hl : 0 < lam₂ P := by
    unfold lam₂; have := P.μ₂_pos; have := P.ρ_pos; positivity
  have hq : 0 < 4 * P.r / lam₂ P := by have := P.r_pos; positivity
  have hs : 1 < Real.sqrt (1 + 4 * P.r / lam₂ P) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  unfold r1 r2
  refine ⟨by linarith, by linarith, by ring⟩

lemma regexp_key (r1 r2 u : ℝ) (h1 : r1 < 0) (hs : r1 + r2 = 1) :
    r2 * Real.exp (r1 * u) + r1 * Real.exp (-r2 * u) ≤ 1 := by
  have hp : 1 ≤ r2 := by linarith
  have hw : 0 < Real.exp u := Real.exp_pos u
  have hb := one_add_mul_self_le_rpow_one_add (s := Real.exp u - 1) (by linarith) hp
  rw [show 1 + (Real.exp u - 1) = Real.exp u by ring, ← Real.exp_mul] at hb
  have he : Real.exp (u * r2) * Real.exp (-r2 * u) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have he2 : Real.exp u * Real.exp (-r2 * u) = Real.exp (r1 * u) := by
    rw [← Real.exp_add]; congr 1; have : r1 = 1 - r2 := by linarith
    subst this; ring
  have hpos := Real.exp_pos (-r2 * u)
  have := mul_le_mul_of_nonneg_right hb hpos.le
  rw [he] at this
  have h3 : r1 * Real.exp (-r2 * u) = Real.exp (-r2 * u) - r2 * Real.exp (-r2 * u) := by
    have hr1 : r1 = 1 - r2 := by linarith
    rw [hr1]; ring
  have h4 : (1 + r2 * (Real.exp u - 1)) * Real.exp (-r2 * u) =
      Real.exp (-r2 * u) + r2 * (Real.exp u * Real.exp (-r2 * u)) - r2 * Real.exp (-r2 * u) := by ring
  rw [he2] at h4
  linarith

theorem solution (P : Params) :
    r1 P < 0 ∧ 0 < r2 P ∧ r1 P < r2 P ∧ r1 P + r2 P = 1 ∧
      ∀ S z : ℝ, U2 P (P.vG, P.vB) S z ≤ U2 P (P.vG, P.vB) S (zstar P) := by
  obtain ⟨h1, h2, hs⟩ := regexp_roots P
  refine ⟨h1, by linarith, by linarith, hs, ?_⟩
  have hvG := P.vG_pos; have hvB := P.vB_neg; have hr := P.r_pos
  set k := P.vG * r2 P / (P.vB * r1 P) with hk
  have hden : 0 < P.vB * r1 P := mul_pos_of_neg_of_neg hvB h1
  have hkpos : 0 < k := div_pos (by nlinarith) hden
  have hexpz : Real.exp (-zstar P) = k := by
    unfold zstar; rw [neg_neg, Real.exp_log hkpos]
  -- the closed form for `z ≤ S`
  have hU : ∀ S z, z ≤ S → U2 P (P.vG, P.vB) S z =
      (Real.exp S * (P.vG * (1 - Real.exp (-r2 P * (S - z))))
        + P.vB * (1 - Real.exp (r1 P * (S - z)))) / ((1 + Real.exp S) * P.r) := by
    intro S z hz
    have : ¬ S < z := not_lt.mpr hz
    simp only [U2, u2, psiPost, piG, piB, if_neg this]
    have := Real.exp_pos S
    field_simp
  have hU0 : ∀ S z, S < z → U2 P (P.vG, P.vB) S z = 0 := by
    intro S z hz
    simp [U2, u2, psiPost, if_pos hz]
  -- case `zstar ≤ S`, `z ≤ S`
  have case1 : ∀ S z, zstar P ≤ S → z ≤ S →
      U2 P (P.vG, P.vB) S z ≤ U2 P (P.vG, P.vB) S (zstar P) := by
    intro S z hzs hz
    rw [hU S z hz, hU S _ hzs]
    have hD : 0 < (1 + Real.exp S) * P.r := by have := Real.exp_pos S; positivity
    rw [div_le_div_iff_of_pos_right hD]
    set G := Real.exp S
    set u := zstar P - z
    set x := S - zstar P
    have hxu : S - z = x + u := by simp only [x, u]; ring
    set a := Real.exp (r1 P * x)
    set b := Real.exp (-r2 P * x)
    have ha : Real.exp (r1 P * (S - z)) = a * Real.exp (r1 P * u) := by
      rw [hxu, ← Real.exp_add]; ring_nf
    have hb : Real.exp (-r2 P * (S - z)) = b * Real.exp (-r2 P * u) := by
      rw [hxu, ← Real.exp_add]; ring_nf
    have hab : a = b * (G * k) := by
      have : Real.exp x = G * k := by
        simp only [x, sub_eq_add_neg, Real.exp_add, hexpz, G]
      rw [← this, ← Real.exp_add]; show Real.exp (r1 P * x) = _; congr 1
      have : r1 P = 1 - r2 P := by linarith
      rw [this]; ring
    have hid : G * P.vG * r2 P * b = P.vB * r1 P * a := by
      have hc : P.vB * r1 P * (P.vG * r2 P / (P.vB * r1 P)) = P.vG * r2 P :=
        mul_div_cancel₀ _ hden.ne'
      rw [hab, hk]; linear_combination (-(b * G)) * hc
    have hkey := regexp_key (r1 P) (r2 P) u h1 hs
    rw [ha, hb]
    set ea := Real.exp (r1 P * u)
    set eb := Real.exp (-r2 P * u)
    have hapos : 0 < a := Real.exp_pos _
    have hK : 0 < P.vB * r1 P * a := mul_pos hden hapos
    -- r2 * r1 * (LHS - RHS) = K * (r1 (1 - eb) + r2 (1 - ea)) ≥ 0 and r1 r2 < 0
    have hprod : r1 P * r2 P < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    have hexp : r1 P * r2 P * ((G * (P.vG * (1 - b * eb)) + P.vB * (1 - a * ea))
        - (G * (P.vG * (1 - b)) + P.vB * (1 - a))) =
        (P.vB * r1 P * a) * (r1 P * (1 - eb) + r2 P * (1 - ea)) := by
      have : G * P.vG * b * r2 P = P.vB * r1 P * a := by linarith
      linear_combination (r1 P * (1 - eb)) * this
    have : 0 ≤ (P.vB * r1 P * a) * (r1 P * (1 - eb) + r2 P * (1 - ea)) :=
      mul_nonneg hK.le (by nlinarith)
    have hsub : (G * (P.vG * (1 - b * eb)) + P.vB * (1 - a * ea))
        - (G * (P.vG * (1 - b)) + P.vB * (1 - a)) ≤ 0 := by
      by_contra hc
      have := mul_neg_of_neg_of_pos hprod (not_le.mp hc)
      linarith
    linarith
  intro S z
  by_cases hzs : zstar P ≤ S
  · by_cases hz : z ≤ S
    · exact case1 S z hzs hz
    · rw [hU0 S z (not_le.mp hz)]
      have := case1 S S hzs le_rfl
      rw [hU S S le_rfl] at this
      simpa using this
  · replace hzs := not_le.mp hzs
    rw [hU0 S _ hzs]
    by_cases hz : z ≤ S
    · rw [hU S z hz]
      have hD : 0 < (1 + Real.exp S) * P.r := by have := Real.exp_pos S; positivity
      apply div_nonpos_of_nonpos_of_nonneg _ hD.le
      set G := Real.exp S
      have hGk : G * k < 1 := by
        have : Real.exp (S - zstar P) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        rwa [sub_eq_add_neg, Real.exp_add, hexpz] at this
      have hG : G * (P.vG * r2 P) < P.vB * r1 P := by
        have : G * k * (P.vB * r1 P) < P.vB * r1 P := by nlinarith
        have hc : P.vB * r1 P * (P.vG * r2 P / (P.vB * r1 P)) = P.vG * r2 P :=
          mul_div_cancel₀ _ hden.ne'
        have : G * k * (P.vB * r1 P) = G * (P.vG * r2 P) := by
          rw [hk]; linear_combination G * hc
        linarith
      have hx : 0 ≤ S - z := by linarith
      set a := Real.exp (r1 P * (S - z))
      set b := Real.exp (-r2 P * (S - z))
      have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hkey := regexp_key (r1 P) (r2 P) (S - z) h1 hs
      have hGpos : 0 < G := Real.exp_pos S
      have h2' : 0 < r2 P := by linarith
      -- r2 * value ≤ vB (1 - r1 b - r2 a) ≤ 0
      have : r2 P * (G * (P.vG * (1 - b)) + P.vB * (1 - a)) ≤ 0 := by
        have e1 : r2 P * (G * (P.vG * (1 - b))) ≤ P.vB * r1 P * (1 - b) := by
          have := mul_le_mul_of_nonneg_right hG.le (sub_nonneg.mpr hb1); nlinarith
        nlinarith
      by_contra hc
      have := mul_pos h2' (not_le.mp hc); linarith
    · rw [hU0 S z (not_le.mp hz)]
