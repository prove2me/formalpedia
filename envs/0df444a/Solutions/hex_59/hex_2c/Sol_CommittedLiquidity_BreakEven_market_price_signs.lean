-- Prove2me | solution 1 for CommittedLiquidity.BreakEven.market_price_signs
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:02.192398+00:00
-- url     : https://prove2.me/submissions/668272e9-52f2-4e75-8311-679c8e0b1c29

import Mathlib
import Definitions.hex_24.hex_57.Def_CommittedLiquidity_BreakEven_Model

open CommittedLiquidity.BreakEven

private lemma price_bounds (p : Params) (hp : p.Standing) (P : ℝ)
    (hlo : p.Plow ≤ P) (hhi : P < p.q * p.D2) :
    0 < p.D1 ∧ 0 < P ∧ p.θG < p.θstar P ∧ p.θstar P < p.θbar := by
  rcases hp with ⟨hW, hr, hq, hb, hbg, _, _, hl, hdf, hq0, hbar⟩
  have hg := hb.trans hbg
  have hgD : p.θG < p.D2 := hl .G
  have hD := hg.trans hgD
  have hq' : 0 < p.q := lt_trans (by positivity) hq0
  let w := (1 - p.E - p.F) * p.rD
  have hw : 0 < w := mul_pos hW (by linarith only [hr])
  have hwq : p.D1 = w * p.q := by unfold Params.D1 w; ring
  have hwD : p.D2 = w + p.F := rfl
  have hd : 0 < p.D1 := by rw [hwq]; exact mul_pos hw hq'
  have hdw : p.D1 < w := by rw [hwq]; exact mul_lt_of_lt_one_right hw hq
  have hlow : p.D1 < p.Plow := by
    unfold Params.Plow
    linarith only [hb, hdw, hdf, hwD]
  have hlow0 := hd.trans hlow
  have hP := hlow0.trans_le hlo
  let d := p.D1 / P
  have hd0 : 0 < d := div_pos hd hP
  have hd1 : d < 1 := (div_lt_one hP).2 (hlow.trans_le hlo)
  have hdl := sub_pos.mpr ((div_lt_one hlow0).2 hlow)
  have hdd : 0 < 1 - p.q * d :=
    sub_pos.mpr ((mul_lt_of_lt_one_left hd0 hq).trans hd1)
  have ht : p.θstar P * (1 - p.q * d) = p.D2 - p.D1 := by
    rw [Params.θstar, mul_div_assoc]
    exact div_mul_cancel₀ _ hdd.ne'
  have htd : p.D2 < p.θstar P := by
    apply lt_of_mul_lt_mul_right _ hdd.le
    rw [ht]
    have hPd : P * d = p.D1 := mul_div_cancel₀ _ hP.ne'
    linarith only [mul_lt_mul_of_pos_right hhi hd0, hPd]
  have hwt : w < p.θstar P * d := by
    change w < p.θstar P * (p.D1 / P)
    rw [← mul_div_assoc, lt_div_iff₀ hP, hwq]
    have hh := hhi.trans (mul_lt_mul_of_pos_left htd hq')
    linarith only [mul_lt_mul_of_pos_left hh hw]
  have htF : p.θstar P * (1 - d) < p.F := by
    linarith only [mul_pos (sub_pos.mpr hq) (sub_pos.mpr hwt), ht, hwq, hwD]
  have hdle : d ≤ p.D1 / p.Plow := div_le_div_of_nonneg_left hd.le hlow0 hlo
  refine ⟨hd, hP, hgD.trans htd, lt_trans ((lt_div_iff₀ hdl).2 ?_) hbar⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left hdle 1)
    (hD.trans htd).le) htF

private lemma regulator_sum (p : Params) (P : ℝ) :
    p.VA P = 2 * (p.D1 / P) *
      ((1 - p.α) * p.probBelow .B (p.θstar P) * p.πs .B P +
        p.α * p.probBelow .G (p.θstar P) * p.πs .G P) := by
  have hs : (Finset.univ : Finset State) = {.G, .B} := rfl
  have hm : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp [Params.VA, hs, hm, Params.prior, Nat.choose]
  ring

private lemma buyer_sum (p : Params) (M : ℕ) (P : ℝ) :
    p.Pi M P =
      ((p.θstar P - p.θB) ^ M * p.πs .B P + p.κ * (p.θstar P - p.θG) ^ M * p.πs .G P) /
      ((p.θstar P - p.θB) ^ M + p.κ * (p.θstar P - p.θG) ^ M) := by
  unfold Params.Pi Params.ωB Params.ωG
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]

private lemma good_pos {x y b g : ℝ} (hx : 0 < x) (hy : 0 < y) (hbg : b < g)
    (h : x * b + y * g = 0) : 0 < g := by
  by_contra! hn
  exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hx (hbg.trans_le hn))
    (mul_nonpos_of_nonneg_of_nonpos hy.le hn)).ne h

private lemma bracket (p : Params) (hp : p.Standing) (P : ℝ)
    (hlo : p.Plow ≤ P) (hhi : P < p.q * p.D2) :
    (p.Pi 2 P = 0 → 0 < p.Pi 1 P ∧ 0 < p.VA P) ∧
    (p.Pi 1 P = 0 → p.Pi 2 P < 0 ∧ p.VA P < 0) := by
  obtain ⟨hd, hP, hgt, htb⟩ := price_bounds p hp P hlo hhi
  rcases hp with ⟨_, _, _, _, hbg, ha, ha', _⟩
  let x := p.θstar P - p.θB
  let y := p.θstar P - p.θG
  let c := (p.θbar - p.θB) / (p.θbar - p.θG)
  let A := p.α / (1 - p.α) * c
  let b := p.πs .B P
  let g := p.πs .G P
  have hx : 0 < x := sub_pos.mpr (hbg.trans hgt)
  have hy : 0 < y := sub_pos.mpr hgt
  have hu := sub_pos.mpr (hbg.trans (hgt.trans htb))
  have hv := sub_pos.mpr (hgt.trans htb)
  have hc : 1 < c := (one_lt_div hv).2 (sub_lt_sub_left hbg _)
  have hc0 := zero_lt_one.trans hc
  have hxy : c * y < x := by
    unfold c x y
    rw [div_mul_eq_mul_div, div_lt_iff₀ hv]
    linarith only [mul_pos (sub_pos.mpr hbg) (sub_pos.mpr htb)]
  have ha0 := sub_pos.mpr ha'
  have hA : 0 < A := mul_pos (div_pos ha ha0) hc0
  have hprofits : b < g := by
    simp only [b, g, Params.πs, Params.lower]
    linarith only [hbg]
  let n₁ := x * b + A * c * y * g
  let n₂ := x ^ 2 * b + A * c * y ^ 2 * g
  let v := x * b + A * y * g
  have hk : p.κ = A * c := by unfold Params.κ A c; rw [sq, mul_assoc]
  have h₁ : p.Pi 1 P = n₁ / (x + A * c * y) := by
    rw [buyer_sum, hk, pow_one, pow_one]
  have h₂ : p.Pi 2 P = n₂ / (x ^ 2 + A * c * y ^ 2) := by
    rw [buyer_sum, hk]
  let s := 2 * (p.D1 / P) * ((1 - p.α) / (p.θbar - p.θB))
  have hs : 0 < s := by unfold s; positivity
  have hV : p.VA P = s * v := by
    rw [regulator_sum]
    simp only [s, v, A, c, x, y, b, g, Params.probBelow, Params.lower]
    field_simp
  have hcompare (hg : 0 < g) : v < n₁ ∧ n₂ < x * v := by
    unfold v n₁ n₂
    have hag := mul_pos (mul_pos hA hy) hg
    constructor
    · linarith only [mul_pos (sub_pos.mpr hc) hag]
    · linarith only [mul_pos (sub_pos.mpr hxy) hag]
  have hd₁ : 0 < x + A * c * y := by positivity
  have hd₂ : 0 < x ^ 2 + A * c * y ^ 2 := by positivity
  rw [h₁, h₂, hV]
  constructor
  · intro he
    have hn : n₂ = 0 := (div_eq_zero_iff.mp he).resolve_right hd₂.ne'
    obtain ⟨hv1, h2v⟩ := hcompare (good_pos (pow_pos hx 2)
      (mul_pos (mul_pos hA hc0) (pow_pos hy 2)) hprofits hn)
    have hv0 : 0 < v := pos_of_mul_pos_right (hn ▸ h2v : 0 < x * v) hx.le
    exact ⟨div_pos (hv0.trans hv1) hd₁, mul_pos hs hv0⟩
  · intro he
    have hn : n₁ = 0 := (div_eq_zero_iff.mp he).resolve_right hd₁.ne'
    obtain ⟨hv1, h2v⟩ := hcompare (good_pos hx
      (mul_pos (mul_pos hA hc0) hy) hprofits hn)
    have hv0 : v < 0 := hv1.trans_eq hn
    exact ⟨div_neg_of_neg_of_pos (h2v.trans (mul_neg_of_pos_of_neg hx hv0)) hd₂,
      mul_neg_of_pos_of_neg hs hv0⟩

theorem solution (p : Params) (hp : p.Standing) (P1 P2 : ℝ)
    (hP1 : p.IsBreakEven 1 P1) (hP2 : p.IsBreakEven 2 P2) :
    0 < p.Pi 1 P2 ∧ p.Pi 2 P1 < 0 ∧ 0 < p.VA P2 ∧ p.VA P1 < 0 := by
  obtain ⟨h12, hv2⟩ := (bracket p hp P2 hP2.1 hP2.2.1).1 hP2.2.2
  obtain ⟨h21, hv1⟩ := (bracket p hp P1 hP1.1 hP1.2.1).2 hP1.2.2
  exact ⟨h12, h21, hv2, hv1⟩
