-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45CutoffWeightBorelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:07:19.206253+00:00
-- url     : https://prove2.me/submissions/023c3af4-c55b-472b-9447-4266bd1b53b8

import Mathlib
import Theorems.hex_b0.hex_a2.Thm_Kyprianou_Ch02_cadlagWeightedJumpSumBorelFunctionalV1
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Positive and negative retained jump masses admit measurable path functionals. -/
theorem solution (T : NNReal) (B : Set ℝ) (hB : MeasurableSet B) (h0 : 0 ∉ B) :
    ∃ G H : (NNReal → ℝ) → ℝ≥0∞, Measurable G ∧ Measurable H ∧
      ∀ f : NNReal → ℝ,
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, 0 < t → ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l)) →
        G f = ∑' s : Ioc (0 : NNReal) T,
          ENNReal.ofReal (if f s - leftLim f s ∈ B then f s - leftLim f s else 0) ∧
        H f = ∑' s : Ioc (0 : NNReal) T,
          ENNReal.ofReal (if f s - leftLim f s ∈ B then -(f s - leftLim f s) else 0) := by
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (if x ∈ B then x else 0)
  let h : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (if x ∈ B then -x else 0)
  classical
  have hm : MeasurableSet {x : ℝ | x ∈ B} := hB
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp (Measurable.ite hm measurable_id measurable_const)
  have hh : Measurable h :=
    ENNReal.measurable_ofReal.comp (Measurable.ite hm measurable_id.neg measurable_const)
  obtain ⟨G,hG,hGr⟩ := Kyprianou.Ch02.cadlagWeightedJumpSumBorelFunctionalV1 T g hg
    (by simp [g,h0])
  obtain ⟨H,hH,hHr⟩ := Kyprianou.Ch02.cadlagWeightedJumpSumBorelFunctionalV1 T h hh
    (by simp [h,h0])
  exact ⟨G,H,hG,hH,fun f hf hl => ⟨hGr f hf hl,hHr f hf hl⟩⟩
