-- Prove2me | solution 1 for RecallTesting.Duopoly.payoffs_rival_no_test
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:15:16.315784+00:00
-- url     : https://prove2.me/submissions/ed5730b4-0a07-41c7-b58c-008231ad8b5b

import Mathlib
import Definitions.hex_13.hex_d2.Def_RecallTesting_Duopoly_Model

namespace RecallTesting.Duopoly
open MeasureTheory

/-- The tie set has measure zero when the qualities differ. -/
lemma tie_null (q p q' p' : ℝ) (h : q ≠ q') :
    volume {ϕ : ℝ | ϕ ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ ϕ * q - p ∧ ϕ * q - p = ϕ * q' - p'} = 0 := by
  refine measure_mono_null (t := {(p - p') / (q - q')}) ?_ (measure_singleton _)
  intro ϕ hϕ
  obtain ⟨-, -, he⟩ := hϕ
  have : q - q' ≠ 0 := sub_ne_zero.mpr h
  rw [Set.mem_singleton_iff, eq_div_iff this]
  linarith

/-- Demand of the higher quality `q` when consumers above the cutoff `t` buy it. -/
lemma demand_high (q p q' p' t : ℝ) (hq : 0 < q) (hqq : q' < q)
    (ht : p - p' = t * (q - q')) (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : p ≤ t * q) :
    demand q p q' p' = 1 - t := by
  have hS : {ϕ : ℝ | ϕ ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ ϕ * q - p ∧ ϕ * q' - p' < ϕ * q - p}
      = Set.Ioc t 1 := by
    ext ϕ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
    have hd : 0 < q - q' := sub_pos.mpr hqq
    constructor
    · rintro ⟨⟨-, h2⟩, -, h4⟩
      refine ⟨?_, h2⟩
      by_contra hc
      push Not at hc
      nlinarith
    · rintro ⟨h2, h3⟩
      refine ⟨⟨by linarith, h3⟩, by nlinarith, by nlinarith⟩
  unfold demand
  rw [hS, tie_null q p q' p' hqq.ne', Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  simp

/-- Demand of the lower quality `q'` when consumers in `[s, t)` buy it. -/
lemma demand_low (q' p' q p s t : ℝ) (hq' : 0 < q') (hqq : q' < q)
    (ht : p - p' = t * (q - q')) (hs : p' = s * q') (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) :
    demand q' p' q p = t - s := by
  have hS : {ϕ : ℝ | ϕ ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ ϕ * q' - p' ∧ ϕ * q - p < ϕ * q' - p'}
      = Set.Ico s t := by
    ext ϕ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    have hd : 0 < q - q' := sub_pos.mpr hqq
    constructor
    · rintro ⟨-, h3, h4⟩
      constructor
      · by_contra hc
        push Not at hc
        nlinarith
      · by_contra hc
        push Not at hc
        nlinarith
    · rintro ⟨h2, h3⟩
      refine ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩
  unfold demand
  rw [hS, tie_null q' p' q p hqq.ne, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
  simp

/-- One-period equilibrium profits for qualities `0 < q' < q` (proof of Lemma 1, p. 35). -/
lemma periodProfit_pair (q q' : ℝ) (h0 : 0 < q') (h : q' < q) :
    periodProfit q q' = 4 * q ^ 2 * (q - q') / (4 * q - q') ^ 2 ∧
    periodProfit q' q = q * q' * (q - q') / (4 * q - q') ^ 2 := by
  have hq : 0 < q := h0.trans h
  have hD : 0 < 4 * q - q' := by linarith
  have hDne : 4 * q - q' ≠ 0 := hD.ne'
  have e1 : eqPrice q q' = 2 * q * (q - q') / (4 * q - q') := by
    simp [eqPrice, h]
  have e2 : eqPrice q' q = q' * (q - q') / (4 * q - q') := by
    simp [eqPrice, h, not_lt.mpr h.le]
  set t := (2 * q - q') / (4 * q - q') with htdef
  set s := (q - q') / (4 * q - q') with hsdef
  have ht : eqPrice q q' - eqPrice q' q = t * (q - q') := by
    rw [e1, e2, htdef]; field_simp
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hD.le
  have ht1 : t ≤ 1 := by rw [htdef, div_le_one hD]; linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hD.le
  have hst : s ≤ t := div_le_div_of_nonneg_right (by linarith) hD.le
  have hp : eqPrice q q' ≤ t * q := by
    rw [e1, htdef, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD]; nlinarith
  have hs : eqPrice q' q = s * q' := by
    rw [e2, hsdef]; field_simp
  constructor
  · unfold periodProfit revenue
    rw [demand_high q _ q' _ t hq h ht ht0 ht1 hp, e1, htdef, one_sub_div hDne,
      div_mul_div_comm, ← sq]
    congr 1; ring
  · unfold periodProfit revenue
    rw [demand_low q' _ q _ s t h0 h ht hs hs0 hst ht1, e2, htdef, hsdef]
    field_simp; ring

lemma periodProfit_self (q : ℝ) : periodProfit q q = 0 := by
  simp [periodProfit, revenue, eqPrice]

end RecallTesting.Duopoly

open RecallTesting.Duopoly in
theorem solution (P : RecallTesting.Duopoly.Params) (hS : P.Standing) :
    RecallTesting.Duopoly.payoff P true false =
      P.V * P.B * (P.V + P.B) / (3 * P.V + 4 * P.B) ^ 2
        + P.θ * (4 * (P.V + P.B) * P.γ / (3 + P.γ) ^ 2) ∧
    RecallTesting.Duopoly.payoff P false false =
      P.θ * (1 - P.θ) * ((P.V + P.B) * (1 - P.γ) * P.γ / (3 + P.γ) ^ 2)
        + (1 - P.θ) * P.θ * (4 * (P.V + P.B) * P.γ / (3 + P.γ) ^ 2) - P.θ * P.ρ := by
  obtain ⟨hV, hB, -, -, -, hγ0, hγ1, -, -⟩ := hS
  have hq : 0 < P.V + P.B := by linarith
  have hl : 0 < (P.V + P.B) * (1 - P.γ) := mul_pos hq (by linarith)
  have hlt : (P.V + P.B) * (1 - P.γ) < P.V + P.B := by nlinarith
  obtain ⟨a1, a2⟩ := periodProfit_pair (P.V + P.B) P.V hV (by linarith)
  obtain ⟨b1, b2⟩ := periodProfit_pair (P.V + P.B) ((P.V + P.B) * (1 - P.γ)) hl hlt
  have a2' : periodProfit P.V (P.V + P.B) = P.V * P.B * (P.V + P.B) / (3 * P.V + 4 * P.B) ^ 2 := by
    rw [a2, show 4 * (P.V + P.B) - P.V = 3 * P.V + 4 * P.B by ring]; ring
  have hqne : P.V + P.B ≠ 0 := hq.ne'
  have h3ne : 3 + P.γ ≠ 0 := by linarith
  have b1' : periodProfit (P.V + P.B) ((P.V + P.B) * (1 - P.γ))
      = 4 * (P.V + P.B) * P.γ / (3 + P.γ) ^ 2 := by
    rw [b1, show 4 * (P.V + P.B) - (P.V + P.B) * (1 - P.γ) = (P.V + P.B) * (3 + P.γ) by ring]
    field_simp; ring
  have b2' : periodProfit ((P.V + P.B) * (1 - P.γ)) (P.V + P.B)
      = (P.V + P.B) * (1 - P.γ) * P.γ / (3 + P.γ) ^ 2 := by
    rw [b2, show 4 * (P.V + P.B) - (P.V + P.B) * (1 - P.γ) = (P.V + P.B) * (3 + P.γ) by ring]
    field_simp; ring
  constructor
  · simp only [payoff, qual1, qual2, failProb, Fintype.sum_bool, if_true, if_false,
      Bool.false_eq_true, periodProfit_self, a2', b1']
    ring
  · simp only [payoff, qual1, qual2, failProb, Fintype.sum_bool, if_true, if_false,
      Bool.false_eq_true, periodProfit_self, b1', b2']
    ring
