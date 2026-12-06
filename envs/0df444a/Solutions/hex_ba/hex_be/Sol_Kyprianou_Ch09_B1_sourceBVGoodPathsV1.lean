-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceBVGoodPathsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:23:36.759901+00:00
-- url     : https://prove2.me/submissions/4a468868-288b-4396-8a31-786d241af58b

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped NNReal
open Kyprianou.Ch09.B1

/-- Valid path and coordinate-measurability data for the actual
bounded-variation source, without asserting the entire raw path
space is a space of càdlàg paths. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J) :
    (∀ t, Measurable (X t)) ∧
      (∀ᵐ w ∂P, X 0 w = 0 ∧
        (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
        (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t))) := by
  refine ⟨?_,?_⟩
  · intro t
    suffices h : Measurable[F t] (X t) from h.mono (F.le t) le_rfl
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    apply le_sup_of_le_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
  · filter_upwards [hX.1.cadlag_ae, hBV.2.2.2.1, hBV.2.2.2.2.1] with w hw hSplit hS
    refine ⟨congrFun hX.1.start_zero w, (fun t => (hw t).1),?_⟩
    intro t
    refine ⟨d * (t : ℝ),?_⟩
    rintro y ⟨s, hs, rfl⟩
    have hS0 : 0 ≤ S s w := by simpa [hS.1] using hS.2 0 s bot_le
    change X s w ≤ d * (t : ℝ)
    rw [hSplit s]
    exact (sub_le_self _ hS0).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hBV.1.le)
