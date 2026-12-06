-- Prove2me | solution 2 for Kyprianou.Ch09.stageC_result_9_10_noReturn
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T02:24:03.198566+00:00
-- url     : https://prove2.me/submissions/c633b04e-4f63-4d56-8b5c-e8818a9635a9

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_d6.hex_16.Thm_Kyprianou_Ch09_stageC_result_9_10_evalZero
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_11.hex_35.Thm_Kyprianou_Ch09_stageC_result_9_10_interlace_of_signs
import Theorems.hex_17.hex_27.Thm_Kyprianou_Ch09_stageC_result_9_10_noReturn_analysis
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
open Filter MeasureTheory Polynomial Set ProbabilityTheory Kyprianou.Ch09
open scoped NNReal ENNReal
private theorem noReturnOfSigns {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n)
    (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily P Y n Q)
    (hSigns : ∀ i : ℕ, 1 ≤ i → i ≤ n → (Q i).eval 0 ≤ 0) :
    ∀ x : ℝ, 0 ≤ x → 0 < (Q n).eval x →
      ∀ y : ℝ, x ≤ y → (Q n).eval x ≤ (Q n).eval y := by
  let f := fun x : ℝ => (Q n).eval x
  let g := fun x : ℝ => (Q n).derivative.eval x
  apply Kyprianou.Ch09.stageC_result_9_10_noReturn_analysis f g
    (fun x => (Q n).hasDerivAt x)
  intro t ht hft
  have hp := Kyprianou.Ch09.stageC_result_9_10_interlace_of_signs P Y n Q hn hQ hSigns t ht hft
  have hrec := hQ.2.1 (n - 1) (Nat.sub_lt (by omega) Nat.one_pos)
  rw [Nat.sub_add_cancel hn] at hrec
  change 0 < (Q n).derivative.eval t
  rw [hrec, Polynomial.eval_mul, Polynomial.eval_C]
  exact mul_pos (by positivity) hp

private theorem momentMonotone (levyMeasure : Measure ℝ) (n k : ℕ) (hk : k ≤ n)
    (h : Kyprianou.Ch09.B1.PositiveJumpMoment levyMeasure n) :
    Kyprianou.Ch09.B1.PositiveJumpMoment levyMeasure k := by
  have hi : Integrable (fun x : ℝ => x ^ n) (levyMeasure.restrict (Ioi 1)) := h
  apply hi.mono' ((continuous_id.pow k).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := (show 1 < x from hx).le
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  change ‖x^k‖ ≤ x^n
  rw [Real.norm_of_nonneg (pow_nonneg hx0 _)]
  exact pow_le_pow_right₀ hx1 hk

theorem solution :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q),
    ∀ x : ℝ, 0 ≤ x → 0 < (Q n).eval x →
      ∀ y : ℝ, x ≤ y → (Q n).eval x ≤ (Q n).eval y := by
  intro Ω E mΩ mE P iP ν iν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  apply noReturnOfSigns (P.prod ν) (B1.expMaximum X e) n Q hn hQ
  intro k hk hkn
  have hm := momentMonotone jumpMeasure n k hkn hmoment
  have hQk : B1.AppellPolynomialFamily (P.prod ν) (B1.expMaximum X e) k Q :=
    ⟨hQ.1, (fun i hi => hQ.2.1 i (hi.trans_le hkn)),
      (fun i hi1 hik => hQ.2.2 i hi1 (hik.trans hkn))⟩
  exact stageC_result_9_10_evalZero P ν F X e jumpMeasure q k Q hX hJump hk hq hm hExp hQk
