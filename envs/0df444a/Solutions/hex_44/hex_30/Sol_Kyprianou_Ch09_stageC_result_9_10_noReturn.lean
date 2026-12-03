-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_noReturn
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T00:34:09.964594+00:00
-- url     : https://prove2.me/submissions/6b0188ca-321e-497c-9e1c-ca7f9c5d48fc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_fd.hex_42.Thm_Kyprianou_Ch09_stageC_result_9_10_interlace
import Theorems.hex_17.hex_27.Thm_Kyprianou_Ch09_stageC_result_9_10_noReturn_analysis
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      ∀ x : ℝ, 0 ≤ x → 0 < (Q n).eval x →
        ∀ y : ℝ, x ≤ y → (Q n).eval x ≤ (Q n).eval y := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨hQ0, hLad, hMom⟩ := hQ
  have hQ' : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
      (Kyprianou.Ch09.B1.expMaximum X e) n Q := ⟨hQ0, hLad, hMom⟩
  intro x hx0 hxpos y hxy
  refine Kyprianou.Ch09.stageC_result_9_10_noReturn_analysis
    (fun t => (Q n).eval t) (fun t => (Q n).derivative.eval t) ?_ ?_ x hx0 hxpos y hxy
  · intro t
    exact (Q n).hasDerivAt t
  · intro t ht0 htpos
    have hA := Kyprianou.Ch09.stageC_result_9_10_interlace
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ' t ht0 htpos
    have h := hLad (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn] at h
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [h, Polynomial.eval_mul, Polynomial.eval_C, hcast]
    exact mul_pos (by exact_mod_cast (by omega : 0 < n)) hA
