-- Prove2me | solution 1 for CryptoMiningMFG.proposition_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:56:16.302817+00:00
-- url     : https://prove2.me/submissions/0084719a-c4a1-4ff2-94cf-ab99fc114a1b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_16.hex_a1.Def_CryptoMiningMFG_IsEquilibrium
import Theorems.hex_5e.hex_4c.Thm_CryptoMiningMFG_value_product_form

import Theorems.hex_ca.hex_66.Thm_CryptoMiningMFG_eq_2_10_all_active
import Theorems.hex_4f.hex_26.Thm_CryptoMiningMFG_const_rate_equilibrium
import Theorems.hex_f5.hex_c4.Thm_CryptoMiningMFG_eq_3_4_value_function

open MeasureTheory CryptoMiningMFG ProbabilityTheory Set Filter
open scoped ENNReal

private noncomputable def response (P : Model) (b : ℝ) : ℝ :=
  if b < P.K * P.w / (P.M * P.c) then
    -P.M * b + Real.sqrt (P.K * P.M * b * P.w / P.c)
  else 0

private lemma feedback_eq (P : Model) (abar : ℝ → ℝ) (ha : Admissible P abar)
    (t : ℝ) (ht : t ∈ Set.Icc P.t0 P.T) (x : ℝ) :
    optRate P abar t x = response P (abar t) := by
  obtain ⟨_, hp, _, hratio⟩ := (value_product_form P abar ha t ht).2 x
  have hdelta := (div_eq_iff hp.ne').mp hratio
  unfold optRate response
  rw [hdelta]
  have hc := P.c_pos.ne'
  have hM := P.M_pos.ne'
  congr 1 <;> congr 1 <;> field_simp [hc, hM, hp.ne']

private lemma star_response (P : Model) : 0 < P.aStar ∧ response P P.aStar = P.aStar := by
  have hw : 0 < P.w := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr P.γ_pos) P.r_pos))) P.γ_pos
  have hM : 0 < 1 + P.M := by linarith [P.M_pos]
  have hp : 0 < P.aStar := div_pos (mul_pos (mul_pos P.K_pos P.M_pos) hw)
    (mul_pos P.c_pos (sq_pos_of_pos hM))
  have H : P.aStar * (P.c * (1+P.M)^2) = P.K * P.M * P.w :=
    (div_mul_cancel₀ _ (mul_ne_zero P.c_pos.ne' (pow_ne_zero _ hM.ne')))
  refine ⟨hp, ?_⟩
  have hbound : P.aStar < P.K * P.w / (P.M * P.c) := by
    apply (lt_div_iff₀ (mul_pos P.M_pos P.c_pos)).mpr
    apply (mul_lt_mul_iff_left₀ P.M_pos).mp
    nlinarith only [H, mul_pos (mul_pos hp P.c_pos) (by linarith [P.M_pos] : 0 < 1 + 2*P.M)]
  rw [response, if_pos hbound]
  have he : P.K * P.M * P.aStar * P.w / P.c = ((1+P.M)*P.aStar)^2 := by
    apply (div_eq_iff P.c_pos.ne').mpr
    linarith only [congrArg (fun z : ℝ => z * P.aStar) H]
  rw [he, Real.sqrt_sq (mul_pos hM hp).le]
  ring

private lemma unique_feedback (P : Model) (m0 : Measure ℝ) [IsProbabilityMeasure m0]
    (abar : ℝ → ℝ) (heq : IsEquilibrium P m0 abar) (t : ℝ) (ht : t ∈ Icc P.t0 P.T) :
    abar t = P.aStar ∧ ∀ x : ℝ, optRate P abar t x = P.aStar ∧ 0 < optRate P abar t x ∧
      P.K * optRate P abar t x / (optRate P abar t x + P.M * abar t) = P.K / (1+P.M) := by
  obtain ⟨hpos, hb⟩ := eq_2_10_all_active P m0 abar heq t ht
  refine ⟨hb, fun x => ?_⟩
  have hx : optRate P abar t x = P.aStar := by
    rw [feedback_eq P abar heq.1 t ht x, hb, (star_response P).2]
  refine ⟨hx, hpos x, ?_⟩
  rw [hx, hb, show P.aStar + P.M * P.aStar = (1+P.M)*P.aStar by ring]
  field_simp [(star_response P).1.ne', show 1+P.M ≠ 0 by linarith [P.M_pos]]

theorem solution (P : Model) (m0 : Measure ℝ) [IsProbabilityMeasure m0] :
    IsEquilibrium P m0 (fun _ => P.aStar) ∧
    (∀ abar : ℝ → ℝ, IsEquilibrium P m0 abar → ∀ t ∈ Set.Icc P.t0 P.T,
      abar t = P.aStar ∧
      ∀ x : ℝ, optRate P abar t x = P.aStar ∧ 0 < optRate P abar t x ∧
        P.K * optRate P abar t x / (optRate P abar t x + P.M * abar t) = P.K / (1 + P.M)) ∧
    (∀ t ∈ Set.Icc P.t0 P.T, ∀ x : ℝ,
      value P t x (fun _ => P.aStar)
          = P.U x * Real.exp (-P.γ * P.w * P.K * (P.T - t) / (1 + P.M) ^ 2) ∧
      costExp P (fun _ => P.aStar) t x (constControl P.aStar) ≠ ⊤ ∧
      -(1 / P.γ) * (costExp P (fun _ => P.aStar) t x (constControl P.aStar)).toReal
          = value P t x (fun _ => P.aStar)) := by
  exact ⟨const_rate_equilibrium P m0, unique_feedback P m0, eq_3_4_value_function P⟩
