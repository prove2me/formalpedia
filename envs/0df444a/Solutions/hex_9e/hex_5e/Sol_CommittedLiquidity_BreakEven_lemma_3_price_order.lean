-- Prove2me | solution 1 for CommittedLiquidity.BreakEven.lemma_3_price_order
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:03.197102+00:00
-- url     : https://prove2.me/submissions/a49fca1b-371f-4291-bbf2-bc5f85545ec8

import Mathlib
import Definitions.hex_24.hex_57.Def_CommittedLiquidity_BreakEven_Model

open CommittedLiquidity.BreakEven

private lemma model_bounds (p : Params) (hp : p.Standing) (hi : p.Plow < p.q * p.D2) :
    0 < p.D1 ∧ p.D1 < p.D2 ∧ 0 < p.q * p.D1 ∧ p.q * p.D1 < p.Plow ∧ 0 < p.κ := by
  obtain ⟨hw, hr, hq, hb, hbg, ha, ha', hd, hf, hq', hbar⟩ := hp
  have hgd : p.θG < p.D2 := hd .G
  have hg := hb.trans hbg
  have hd2 := hg.trans hgd
  have hq0 : 0 < p.q := lt_trans (by positivity) hq'
  have hw' : 0 < p.D2 - p.F := by
    rw [Params.D2, add_sub_cancel_right]
    exact mul_pos hw (lt_trans zero_lt_one hr)
  have he : p.D1 = (p.D2 - p.F) * p.q := by
    unfold Params.D1 Params.D2
    ring
  have hd1 : 0 < p.D1 := he.symm ▸ mul_pos hw' hq0
  have hsmall : p.D1 < p.D2 - p.F := by
    rw [he]
    exact mul_lt_of_lt_one_right hw' hq
  have hlow : p.D1 < p.Plow := by
    unfold Params.Plow
    linarith only [hsmall, hf, hb]
  have hl := hd1.trans hlow
  have hdb : p.D2 < p.θbar := by
    apply lt_trans _ hbar
    rw [lt_div_iff₀ (sub_pos.mpr ((div_lt_one hl).mpr hlow)), mul_sub, mul_one,
      ← mul_div_assoc]
    have h : p.D2 - p.F < p.D2 * p.D1 / p.Plow := by
      rw [lt_div_iff₀ hl, he]
      calc
        _ < (p.D2 - p.F) * (p.q * p.D2) := mul_lt_mul_of_pos_left hi hw'
        _ = _ := by ring
    linarith only [h]
  refine ⟨hd1, by linarith only [hf, hsmall, hd1], mul_pos hq0 hd1,
    (mul_lt_of_lt_one_left hd1 hq).trans hlow, ?_⟩
  have hgbar := hgd.trans hdb
  unfold Params.κ
  exact mul_pos (div_pos ha (sub_pos.mpr ha'))
    (pow_pos (div_pos (sub_pos.mpr (hbg.trans hgbar)) (sub_pos.mpr hgbar)) _)

private lemma threshold_bounds (p : Params) (P : ℝ)
    (hd : 0 < p.D1) (hq : 0 < p.q * p.D1) (hl : p.q * p.D1 < p.Plow)
    (hlo : p.Plow ≤ P) (hhi : P < p.q * p.D2) :
    0 < P ∧ 0 < 1 - p.q * p.D1 / P ∧ p.D2 < p.θstar P := by
  have hlt := hl.trans_le hlo
  have hP := hq.trans hlt
  have hden := sub_pos.mpr ((div_lt_one hP).mpr hlt)
  refine ⟨hP, hden, ?_⟩
  rw [Params.θstar, lt_div_iff₀ hden, mul_sub, mul_one, ← mul_div_assoc]
  have h : p.D1 < p.D2 * (p.q * p.D1) / P := by
    rw [lt_div_iff₀ hP]
    calc
      _ < p.D1 * (p.q * p.D2) := mul_lt_mul_of_pos_left hhi hd
      _ = _ := by ring
  linarith only [h]

private lemma price_identity (p : Params) (M : ℕ) (P : ℝ) (hk : 0 < p.κ)
    (hbg : p.θB < p.θG) (ht : p.θG < p.θstar P) (hz : p.Pi M P = 0) :
    2 * P = p.θstar P + p.θB + p.ωG M (p.θstar P) * (p.θG - p.θB) := by
  have hs : p.ωB M (p.θstar P) + p.ωG M (p.θstar P) = 1 := by
    have hb := sub_pos.mpr (hbg.trans ht)
    have hg := sub_pos.mpr ht
    unfold Params.ωB Params.ωG
    rw [← add_div, div_self (by positivity)]
  unfold Params.Pi at hz
  rw [eq_sub_of_add_eq hs] at hz
  simp only [Params.πs, Params.lower] at hz
  linarith only [hz]

private lemma posterior_order (p : Params) (hk : 0 < p.κ) (hbg : p.θB < p.θG)
    (t₁ t₂ : ℝ) (ht : p.θG < t₂) (hle : t₂ ≤ t₁) :
    p.ωG 2 t₂ < p.ωG 1 t₁ := by
  have hg := sub_pos.mpr ht
  have hb := sub_pos.mpr (hbg.trans ht)
  have hg' := sub_pos.mpr (ht.trans_le hle)
  have hb' := sub_pos.mpr ((hbg.trans ht).trans_le hle)
  have hr : (t₂ - p.θG) * (t₁ - p.θB) ≤ (t₁ - p.θG) * (t₂ - p.θB) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hbg.le)]
  have hcross : (t₂ - p.θG)^2 * (t₁ - p.θB) < (t₁ - p.θG) * (t₂ - p.θB)^2 := by
    calc
      _ = (t₂ - p.θG) * ((t₂ - p.θG) * (t₁ - p.θB)) := by ring
      _ ≤ (t₂ - p.θG) * ((t₁ - p.θG) * (t₂ - p.θB)) :=
        mul_le_mul_of_nonneg_left hr hg.le
      _ < (t₂ - p.θB) * ((t₁ - p.θG) * (t₂ - p.θB)) :=
        mul_lt_mul_of_pos_right (sub_lt_sub_left hbg t₂) (mul_pos hg' hb)
      _ = _ := by ring
  simp only [Params.ωG, pow_one]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hcross hk]

theorem solution (p : Params) (hp : p.Standing) (P1 P2 : ℝ)
    (hP1 : p.IsBreakEven 1 P1) (hP2 : p.IsBreakEven 2 P2) :
    P2 < P1 ∧ p.θstar P1 < p.θstar P2 := by
  obtain ⟨hl1, hu1, hz1⟩ := hP1
  obtain ⟨hl2, hu2, hz2⟩ := hP2
  obtain ⟨hd, hdd, hq, hl, hk⟩ := model_bounds p hp (hl1.trans_lt hu1)
  obtain ⟨h1, hd1, ht1⟩ := threshold_bounds p P1 hd hq hl hl1 hu1
  obtain ⟨h2, hd2, ht2⟩ := threshold_bounds p P2 hd hq hl hl2 hu2
  have hord : p.θstar P1 < p.θstar P2 ↔ P2 < P1 := by
    unfold Params.θstar
    rw [div_lt_div_iff₀ hd1 hd2, mul_lt_mul_iff_right₀ (sub_pos.mpr hdd),
      sub_lt_sub_iff_left, div_lt_div_iff₀ h1 h2, mul_lt_mul_iff_right₀ hq]
  obtain ⟨_, _, _, _, hbg, _, _, hlow, _⟩ := hp
  have hgd : p.θG < p.D2 := hlow .G
  suffices h : P2 < P1 from ⟨h, hord.mpr h⟩
  by_contra! hle
  have ht := le_of_not_gt (mt hord.mp (not_lt.mpr hle))
  have hw := posterior_order p hk hbg _ _ (hgd.trans ht2) ht
  have he1 := price_identity p 1 P1 hk hbg (hgd.trans ht1) hz1
  have he2 := price_identity p 2 P2 hk hbg (hgd.trans ht2) hz2
  linarith only [he1, he2, ht, hle, mul_lt_mul_of_pos_right hw (sub_pos.mpr hbg)]
