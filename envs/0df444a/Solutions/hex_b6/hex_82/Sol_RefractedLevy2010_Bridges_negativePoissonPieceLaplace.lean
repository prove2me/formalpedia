-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativePoissonPieceLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:29:37.559355+00:00
-- url     : https://prove2.me/submissions/2acbb29d-0e39-4ab9-9798-6c2d1251a7ad

import Mathlib
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

theorem solution {Ω E : Type} [MeasurableSpace E] [MeasurableSpace Ω] [Nonempty E]
    {K : ℕ → Ω → ℕ} {J : ℕ → ℕ → Ω → E}
    {m : Measure E} [SigmaFinite m] {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : IsPoissonPointFamily K J m P)
    (f : E → ℝ) (hf : Measurable f) (hneg : ∀ x,f x≤0) (k : ℕ) :
    (∫ ω,Real.exp (pieceSum K J f k ω) ∂P) =
      Real.exp (∫ x in prmPiece m k, (Real.exp (f x)-1) ∂m) := by
  let w (x : E) : ℂ := Real.exp (f x)
  have hm : Measurable w := Complex.continuous_ofReal.measurable.comp hf.exp
  have hb (x : E) : ‖w x‖≤1 := by
    simp only [w,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (hneg _)
  have hL := integral_pieceProd_eq_exp (k := k) hd hm hb
  have hw (ω : Ω) : (∏ j ∈ Finset.range (K k ω), w (J k j ω)) =
      (Real.exp (pieceSum K J f k ω):ℂ) := by
    simp only [w,pieceSum,Real.exp_sum,Complex.ofReal_prod]
  simp_rw [hw] at hL
  have hL' : (∫ ω,Real.exp (pieceSum K J f k ω) ∂P) =
      Real.exp ((m (prmPiece m k)).toReal*((∫ x,Real.exp (f x) ∂prmPieceLaw m k)-1)) := by
    change (∫ ω,(Real.exp (pieceSum K J f k ω):ℂ) ∂P) =
      Complex.exp ((m (prmPiece m k)).toReal*((∫ x, w x ∂prmPieceLaw m k)-1)) at hL
    rw [integral_complex_ofReal] at hL
    have hI : (∫ x, w x ∂prmPieceLaw m k) = (∫ x, Real.exp (f x) ∂prmPieceLaw m k : ℝ) := by
      exact integral_complex_ofReal
    rw [hI,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_exp] at hL
    exact Complex.ofReal_injective hL
  rw [hL']
  congr 1
  by_cases h0 : m (prmPiece m k)=0
  · rw [h0,ENNReal.toReal_zero,zero_mul]
    exact (setIntegral_measure_zero _ h0).symm
  · have hA : Integrable (fun x => Real.exp (f x)) (prmPieceLaw m k) := by
      apply (integrable_const (1:ℝ)).mono' hf.exp.aestronglyMeasurable
      exact .of_forall fun x => by simpa only [w,Complex.norm_real] using hb x
    have hS : (∫ x,Real.exp (f x) ∂prmPieceLaw m k)-1 =
        ∫ x,Real.exp (f x)-1 ∂prmPieceLaw m k := by
      rw [integral_sub hA (integrable_const _)]
      simp
    rw [hS]
    exact integral_smul_prmPieceLaw h0 (fun x => Real.exp (f x)-1)
