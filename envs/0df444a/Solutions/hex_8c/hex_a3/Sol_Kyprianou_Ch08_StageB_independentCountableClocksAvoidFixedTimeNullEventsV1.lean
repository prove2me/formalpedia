-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.independentCountableClocksAvoidFixedTimeNullEventsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:19:34.132944+00:00
-- url     : https://prove2.me/submissions/561d51bd-6785-4334-bdaa-d5f37f6244ca

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [SFinite P] [SFinite Q]
    (T : ℕ → Ω → ℝ≥0) (hT : ∀ n, Measurable (T n))
    (J : ℝ≥0 × Ω' → ℝ) (hJ : Measurable J)
    (h0 : ∀ t : ℝ≥0, ∀ᵐ w ∂Q, J (t,w) = 0) :
    ∀ᵐ p ∂(P.prod Q), ∀ n : ℕ, J (T n p.1,p.2) = 0 := by
  apply ae_all_iff.mpr
  intro n
  have hP : Measurable (fun p : Ω × Ω' => (T n p.1,p.2)) :=
    ((hT n).comp measurable_fst).prodMk measurable_snd
  have hMeas : MeasurableSet {p : Ω × Ω' | J (T n p.1,p.2) = 0} :=
    measurableSet_eq_fun (hJ.comp hP) measurable_const
  exact (Measure.ae_prod_iff_ae_ae hMeas).mpr (Eventually.of_forall fun w => h0 (T n w))
