-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.finiteLifetimeMultiplicativeSurvivalExp
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:18:17.549159+00:00
-- url     : https://prove2.me/submissions/0170fe62-0334-441e-8bed-b29e8341445e

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_36.hex_a4.Thm_Kyprianou_Ch06_WorkerC_monotoneMultiplicativeSurvivalExp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A finite positive lifetime with multiplicative survival has
strictly positive exponential killing rate. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (T : Omega → WithTop NNReal) (hT : Measurable T)
    (hPos : ∃ t : NNReal, 0 < t ∧ 0 < P {w | (t : WithTop NNReal) < T w})
    (hFinite : ∀ᵐ w ∂P, T w ≠ ⊤)
    (hMul : ∀ s t : NNReal, P {w | ((s+t : NNReal) : WithTop NNReal) < T w} =
      P {w | (s : WithTop NNReal) < T w} * P {w | (t : WithTop NNReal) < T w}) :
    ∃ q : Real, 0 < q ∧ ∀ t : NNReal,
      P {w | (t : WithTop NNReal) < T w} = ENNReal.ofReal (Real.exp (-q*(t : Real))) := by
  let p : NNReal → ENNReal := fun t => P {w | (t : WithTop NNReal) < T w}
  have hb (t : NNReal) : p t ≤ 1 := by
    change P {w | (t : WithTop NNReal) < T w} ≤ 1
    simpa using measure_mono (μ := P) (subset_univ {w | (t : WithTop NNReal) < T w})
  have ha : Antitone p := by
    intro a b hab
    exact measure_mono (fun w hw => (WithTop.coe_le_coe.mpr hab).trans_lt hw)
  obtain ⟨q,hq,he,hlt⟩ :=
    Kyprianou.Ch06.WorkerC.monotoneMultiplicativeSurvivalExp p hb ha hMul hPos
  refine ⟨q,hlt.mp ?_,he⟩
  by_contra! hn
  have hfull (n : Nat) : P {w | ((n : NNReal) : WithTop NNReal) < T w} = 1 :=
    le_antisymm (hb n) (hn n)
  have hAE (n : Nat) : ∀ᵐ w ∂P, ((n : NNReal) : WithTop NNReal) < T w := by
    apply (ae_iff_measure_eq ((measurableSet_lt measurable_const hT).nullMeasurableSet)).mpr
    simpa using hfull n
  obtain ⟨w,hw,hfin⟩ := ((ae_all_iff.mpr hAE).and hFinite).exists
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨n,hn'⟩ := exists_nat_gt t
  have hh := hw n
  rw [← ht] at hh
  exact (not_lt_of_ge (WithTop.coe_le_coe.mpr hn'.le)) hh
