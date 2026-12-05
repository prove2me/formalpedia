-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.withDensityCancelAddedNonnegativeRealDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:14:17.253635+00:00
-- url     : https://prove2.me/submissions/d8ded6c2-703b-4495-aa46-d67024733c3e

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {E : Type*} [MeasurableSpace E] (μ U : Measure E)
    [SigmaFinite μ] [IsFiniteMeasure U]
    (F G : E → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hG0 : ∀ᵐ z ∂μ, 0 ≤ G z)
    (h : U + μ.withDensity (fun z => ENNReal.ofReal (G z)) =
      μ.withDensity (fun z => ENNReal.ofReal (F z))) :
    U = μ.withDensity (fun z => ENNReal.ofReal (F z - G z)) := by
  have hUF : U ≤ μ.withDensity (fun z => ENNReal.ofReal (F z)) := by
    rw [← h]
    exact Measure.le_add_right le_rfl
  have hAC : U ≪ μ :=
    hUF.absolutelyContinuous.trans (withDensity_absolutelyContinuous μ _)
  have hU : μ.withDensity (U.rnDeriv μ) = U :=
    Measure.withDensity_rnDeriv_eq _ _ hAC
  have hSum : μ.withDensity (fun z => U.rnDeriv μ z + ENNReal.ofReal (G z)) =
      μ.withDensity (fun z => ENNReal.ofReal (F z)) := by
    change μ.withDensity (U.rnDeriv μ + fun z => ENNReal.ofReal (G z)) = _
    rw [withDensity_add_left (Measure.measurable_rnDeriv _ _), hU, h]
  have hEq := (withDensity_eq_iff_of_sigmaFinite
    ((Measure.measurable_rnDeriv _ _).add hG.ennreal_ofReal).aemeasurable
    hF.ennreal_ofReal.aemeasurable).mp hSum
  rw [← hU]
  apply withDensity_congr_ae
  filter_upwards [hEq, hG0] with z hz h0
  have hz' : U.rnDeriv μ z + ENNReal.ofReal (G z) = ENNReal.ofReal (F z) := hz
  rw [ENNReal.ofReal_sub _ h0, ← hz', ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
