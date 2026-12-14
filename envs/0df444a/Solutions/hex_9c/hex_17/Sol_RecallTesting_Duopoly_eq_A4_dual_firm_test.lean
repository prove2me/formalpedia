-- Prove2me | solution 1 for RecallTesting.Duopoly.eq_A4_dual_firm_test
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:05.853393+00:00
-- url     : https://prove2.me/submissions/f5e272b0-cfe5-4f06-89f2-8b635df9a8d0

import Mathlib
import Definitions.hex_13.hex_d2.Def_RecallTesting_Duopoly_Model

open RecallTesting.Duopoly MeasureTheory

private lemma strict_demand {q p r s c : ℝ} {I : Set ℝ}
    (hwin : ∀ z : ℝ, (z ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ z * q - p ∧
      z * r - s < z * q - p) ↔ z ∈ I)
    (htie : ∀ z : ℝ, z * q - p = z * r - s → z = c) :
    demand q p r s = (volume I).toReal := by
  have hw : {z : ℝ | z ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ z * q - p ∧
      z * r - s < z * q - p} = I := Set.ext hwin
  have ht : volume {z : ℝ | z ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ z * q - p ∧
      z * q - p = z * r - s} = 0 := by
    apply measure_mono_null (t := {c}) _ (by simp)
    exact fun z hz => Set.mem_singleton_iff.mpr (htie z hz.2.2)
  simp only [demand, hw, ht, ENNReal.toReal_zero, mul_zero, add_zero]

private lemma unequal_profits {l h : ℝ} (hl : 0 < l) (hlt : l < h) :
    periodProfit h l = 4 * h ^ 2 * (h - l) / (4 * h - l) ^ 2 ∧
    periodProfit l h = l * h * (h - l) / (4 * h - l) ^ 2 := by
  let x := (h - l) / (4 * h - l)
  let y := (2 * h - l) / (4 * h - l)
  have hd : 0 < 4 * h - l := by linarith
  have hg : 0 < h - l := sub_pos.mpr hlt
  have hx : 0 ≤ x := (div_pos hg hd).le
  have hxy : x ≤ y := (div_le_div_iff_of_pos_right hd).mpr (by linarith)
  have hy : y ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ph : eqPrice h l = 2 * h * (h - l) / (4 * h - l) := if_pos hlt
  have pl : eqPrice l h = l * (h - l) / (4 * h - l) := by
    simp [eqPrice, hlt, not_lt.mpr hlt.le]
  have afford (z : ℝ) : 0 ≤ z * l - eqPrice l h ↔ x ≤ z := by
    rw [sub_nonneg, show eqPrice l h = x * l by rw [pl]; unfold x; ring,
      mul_le_mul_iff_left₀ hl]
  have gap (z : ℝ) : z * h - eqPrice h l - (z * l - eqPrice l h) =
      (z - y) * (h - l) := by
    rw [ph, pl]
    unfold y
    ring
  have high (z : ℝ) : z * l - eqPrice l h < z * h - eqPrice h l ↔ y < z := by
    rw [← sub_pos, gap, mul_pos_iff_of_pos_right hg, sub_pos]
  have low (z : ℝ) : z * h - eqPrice h l < z * l - eqPrice l h ↔ z < y := by
    rw [← sub_neg, gap, ← zero_mul (h - l), mul_lt_mul_iff_left₀ hg, sub_neg]
  have tie (z : ℝ) (he : z * h - eqPrice h l = z * l - eqPrice l h) : z = y := by
    rw [← sub_eq_zero, gap, mul_eq_zero] at he
    exact sub_eq_zero.mp (he.resolve_right hg.ne')
  have dh : demand h (eqPrice h l) l (eqPrice l h) = (volume (Set.Ioc y 1)).toReal := by
    apply strict_demand _ tie
    intro z
    constructor
    · exact fun hz => ⟨(high z).mp hz.2.2, hz.1.2⟩
    · rintro ⟨hyz, hz⟩
      have hxz := hxy.trans hyz.le
      have hw := (high z).mpr hyz
      exact ⟨⟨hx.trans hxz, hz⟩, ((afford z).mpr hxz).trans hw.le, hw⟩
  have dl : demand l (eqPrice l h) h (eqPrice h l) = (volume (Set.Ico x y)).toReal := by
    apply strict_demand _ (fun z he => tie z he.symm)
    intro z
    rw [afford, low]
    exact ⟨fun hz => hz.2, fun hz => ⟨⟨hx.trans hz.1, hz.2.le.trans hy⟩, hz⟩⟩
  unfold periodProfit revenue
  rw [dh, dl, Real.volume_Ioc, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hy),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), ph, pl]
  unfold x y
  rw [one_sub_div hd.ne', div_sub_div_same]
  constructor <;> rw [div_mul_div_comm, ← sq] <;> congr 1 <;> ring

private lemma cutoff_iff {b q d e g t r δ : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (ht : 0 < t) :
    4 * q ^ 2 * b / d - t * (r + δ * (4 * q ^ 2 * b / d)) +
      t * (q * (1 - g) * g / e) ≤ 0 ↔
    0 < q * (4 * b * q * e * δ - d * (1 - g) * g) + d * e * r ∧
    4 * b * q ^ 2 * e / (q * (4 * b * q * e * δ - d * (1 - g) * g) + d * e * r) ≤ t := by
  let N := q * (4 * b * q * e * δ - d * (1 - g) * g) + d * e * r
  have calcPay :
      (4 * q ^ 2 * b / d - t * (r + δ * (4 * q ^ 2 * b / d)) +
        t * (q * (1 - g) * g / e)) * (d * e) = 4 * b * q ^ 2 * e - t * N := by
    unfold N
    field_simp
    ring
  rw [← mul_le_mul_iff_left₀ (mul_pos hd he), calcPay, zero_mul, sub_nonpos]
  constructor
  · intro h
    have hp : 0 < t * N := lt_of_lt_of_le (by positivity) h
    have hn := (mul_pos_iff_of_pos_left ht).mp hp
    exact ⟨hn, (div_le_iff₀ hn).mpr h⟩
  · exact fun ⟨hn, h⟩ => (div_le_iff₀ hn).mp h

theorem solution (P : Params) (hS : P.Standing) :
    payoff P false true ≤ payoff P true true ↔ 0 < denST P ∧ thetaST P ≤ P.θ := by
  obtain ⟨hv, hb, _, _, _, hg, hg1, ht, _⟩ := hS
  have hq := add_pos hv hb
  have hfirst : periodProfit (P.V + P.B) P.V =
      4 * (P.V + P.B) ^ 2 * P.B / (3 * P.V + 4 * P.B) ^ 2 := by
    rw [(unequal_profits hv (lt_add_of_pos_right P.V hb)).1, add_sub_cancel_left,
      show 4 * (P.V + P.B) - P.V = 3 * P.V + 4 * P.B by ring]
  have hfail : periodProfit ((P.V + P.B) * (1 - P.γ)) (P.V + P.B) =
      (P.V + P.B) * (1 - P.γ) * P.γ / (3 + P.γ) ^ 2 := by
    have hlt := mul_lt_of_lt_one_right hq (sub_lt_self 1 hg)
    rw [(unequal_profits (mul_pos hq (sub_pos.mpr hg1)) hlt).2,
      show 4 * (P.V + P.B) - (P.V + P.B) * (1 - P.γ) =
        (P.V + P.B) * (3 + P.γ) by ring]
    field_simp
    ring
  have heq (q : ℝ) : periodProfit q q = 0 := by simp [periodProfit, revenue, eqPrice]
  simp [payoff, qual1, qual2, failProb, heq, hfirst, hfail]
  exact cutoff_iff hb hq (by positivity) (by positivity) ht
