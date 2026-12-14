-- Prove2me | solution 1 for PostTradeFees.Welfare.equation_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:51.362016+00:00
-- url     : https://prove2.me/submissions/6311ba71-c682-45cc-9a8d-438f7fedc151

import Mathlib
import Definitions.hex_e0.hex_4c.Def_PostTradeFees_Welfare_Model

open PostTradeFees.Welfare

open Classical in
private lemma trade_balance {N : ℕ} {other : Prop} {φ : Fin 3 → ℝ}
    (h : MarkovChain.IsStationary (chain N True other) φ) :
    φ 0 + (φ 1 + φ 2) = 1 ∧
    φ 1 = φ 0 * (1 / (2 * (N : ℝ))) ∧
    φ 2 = φ 0 * (if other then ((N : ℝ) - 1) / (2 * (N : ℝ)) else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Fin.sum_univ_succ] using h.1.2
  · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, chain] using (congrFun h.2 1).symm
  · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, chain] using (congrFun h.2 2).symm

private lemma welfare_by_rates (P : Params) (φ : Fin 3 → ℝ) (ht : tradingRate φ ≠ 0) :
    welfare P φ = tradingRate φ * (P.Vh - P.Vl - 2 * P.c * (1 - internalizationRate φ)) := by
  unfold tradingRate at ht
  unfold welfare tradingRate internalizationRate
  field_simp
  ring

theorem solution (P : Params) (hS : P.Standing)
    (φa φo : Fin 3 → ℝ)
    (hφa : MarkovChain.IsStationary (chainAll P.N) φa)
    (hφo : MarkovChain.IsStationary (chainOwn P.N) φo) :
    tradingRate φa = 1 / 3 ∧
    internalizationRate φa = 1 / (P.N : ℝ) ∧
    tradingRate φo = 1 / (2 * (P.N : ℝ) + 1) ∧
    internalizationRate φo = 1 ∧
    welfare P φa =
      (1 / 3 : ℝ) * (P.Vh - P.Vl - 2 * P.c * (((P.N : ℝ) - 1) / (P.N : ℝ))) ∧
    welfare P φo = (1 / (2 * (P.N : ℝ) + 1)) * (P.Vh - P.Vl) ∧
    welfare P φa =
      tradingRate φa * (P.Vh - P.Vl - 2 * P.c * (1 - internalizationRate φa)) ∧
    welfare P φo =
      tradingRate φo * (P.Vh - P.Vl - 2 * P.c * (1 - internalizationRate φo)) := by
  have hn : 1 < (P.N : ℝ) := by exact_mod_cast hS.1
  have hn0 : 0 < (P.N : ℝ) := lt_trans zero_lt_one hn
  unfold chainAll at hφa
  unfold chainOwn at hφo
  obtain ⟨ha, ha1, ha2⟩ := trade_balance hφa
  obtain ⟨ho, ho1, ho2⟩ := trade_balance hφo
  simp only [if_true] at ha2
  simp only [if_false, mul_zero] at ho2
  have hhalf : 1 / (2 * (P.N : ℝ)) + ((P.N : ℝ) - 1) / (2 * (P.N : ℝ)) = 1 / 2 := by
    field_simp
    ring
  have hsum : φa 1 + φa 2 = φa 0 * (1 / 2) := by
    rw [ha1, ha2, ← mul_add, hhalf]
  have ta : tradingRate φa = 1 / 3 := by
    unfold tradingRate
    linarith only [ha, hsum]
  have ia : internalizationRate φa = 1 / (P.N : ℝ) := by
    have ha0 : φa 0 = 2 / 3 := by linarith only [ha, hsum]
    change φa 1 / tradingRate φa = _
    rw [ha1, ha0, ta]
    field_simp
  have toRate : tradingRate φo = 1 / (2 * (P.N : ℝ) + 1) := by
    rw [← mul_div_assoc, mul_one, eq_div_iff (by positivity)] at ho1
    unfold tradingRate
    rw [ho2, add_zero, eq_div_iff (by positivity)]
    linarith only [ho, ho1, ho2]
  have ht : tradingRate φo ≠ 0 := by rw [toRate]; positivity
  have io : internalizationRate φo = 1 := by
    have h : φo 1 = tradingRate φo := by simp [tradingRate, ho2]
    change φo 1 / tradingRate φo = _
    rw [h, div_self ht]
  have wa := welfare_by_rates P φa (by rw [ta]; norm_num)
  have wo := welfare_by_rates P φo ht
  refine ⟨ta, ia, toRate, io, ?_, ?_, wa, wo⟩
  · have hx : 1 - 1 / (P.N : ℝ) = ((P.N : ℝ) - 1) / (P.N : ℝ) := by
      rw [sub_div, div_self hn0.ne']
    rw [wa, ta, ia, hx]
  · rw [wo, toRate, io, sub_self, mul_zero, sub_zero]
