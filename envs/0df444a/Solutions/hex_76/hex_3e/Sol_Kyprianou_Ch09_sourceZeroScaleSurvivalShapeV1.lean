-- Prove2me | solution 1 for Kyprianou.Ch09.sourceZeroScaleSurvivalShapeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:39:23.745581+00:00
-- url     : https://prove2.me/submissions/b25a2122-937d-4782-85ae-ce214a754074

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_11.hex_25.Thm_Kyprianou_Ch08_StageB_sourceSurvivalScaleFromPositiveDriftV1
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_81.hex_7b.Thm_Kyprianou_Ch09_scaleRiseFromSurvivalV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hV : HasSourceScaleFamily ψ V) (hDrift : DriftsToPositiveInfinity P D.X)
    (hm : ∀ t, AEMeasurable (D.X t) P)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => D.X s w) (Ici t) t)
    (hLower : ∀ᵐ w ∂P, ∃ b : ℝ, ∀ t : ℝ≥0, b ≤ D.X t w)
    (hNeg : ∀ a < 0, ∃ t : ℝ≥0, 0 < t ∧ 0 < P {w | D.X t w < a}) :
    MonotoneOn (V 0) (Ici 0) ∧ ∀ x > 0, ∃ y, x < y ∧ V 0 x < V 0 y := by
  classical
  let A := fun x : ℝ => {w | NeverNegative D.X x w}
  have hA : Monotone A := by
    intro x y hxy w hw t ht
    have h := hw t ht
    linarith
  obtain ⟨S,hSC,hSD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let _ : Countable S := hSC.to_subtype
  let I := {u : S // 0 < u.1}
  have hNm (x : ℝ) : NullMeasurableSet (A x) P := by
    let B : Set Ω := {w | ∀ u : I, 0 ≤ x + D.X u.1.1 w}
    have hB : NullMeasurableSet B P := by
      rw [show B = ⋂ u : I, {w | 0 ≤ x + D.X u.1.1 w} by ext w; simp [B]]
      exact NullMeasurableSet.iInter (fun u => nullMeasurableSet_le
        aemeasurable_const (aemeasurable_const.add (hm u.1.1)))
    have hEq : A x =ᵐ[P] B := by
      filter_upwards [hr] with w hw
      exact propext (neverNegative_iff_densePositiveV1 D.X x w S hSD hw)
    exact hB.congr hEq.symm
  have hFull : ∀ᵐ w ∂P, ∃ n : ℕ, w ∈ A (n : ℝ) := by
    filter_upwards [hLower] with w ⟨b,hb⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (-b)
    refine ⟨n,?_⟩
    intro t _
    linarith [hb t]
  have hR (x : ℝ) (hx : 0 ≤ x) : 0 < P (A x)ᶜ := by
    obtain ⟨t,ht,hp⟩ := hNeg (-x - 1) (by linarith)
    refine hp.trans_le (measure_mono ?_)
    intro w hw hA'
    change D.X t w < -x - 1 at hw
    have h := hA' t ht
    linarith
  obtain ⟨c,hc,hEq⟩ := sourceSurvivalScaleFromPositiveDriftV1 Ω P D ψ V hψ hV hDrift
  exact Kyprianou.Ch09.scaleRiseFromSurvivalV1 P A (V 0) c hc.1 hA (fun x _ => hNm x) hFull hR hEq
