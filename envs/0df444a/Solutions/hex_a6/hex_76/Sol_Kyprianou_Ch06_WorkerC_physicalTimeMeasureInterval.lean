-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.physicalTimeMeasureInterval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:34:46.058663+00:00
-- url     : https://prove2.me/submissions/707d103d-1c36-4587-94fc-faa1a45f91ab

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The pushed-forward positive real Lebesgue measure has ordinary length
on nonnegative chronological intervals. -/
theorem solution (a b : NNReal) (hab : a ≤ b) :
    let V := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
    V (Icc 0 b) = ENNReal.ofReal (b : Real) ∧
    V (Ioc a b) = ENNReal.ofReal ((b : Real)-(a : Real)) := by
  dsimp only
  have hm : Measurable Real.toNNReal := by fun_prop
  rw [Measure.map_apply hm measurableSet_Icc, Measure.map_apply hm measurableSet_Ioc,
    Measure.restrict_apply (hm measurableSet_Icc), Measure.restrict_apply (hm measurableSet_Ioc)]
  have h1 : Real.toNNReal ⁻¹' Icc 0 b ∩ Ici 0 = Icc (0 : Real) (b : Real) := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_Icc,mem_Ici,zero_le,true_and]
    constructor
    · rintro ⟨hx,h0⟩
      exact ⟨h0, Real.toNNReal_le_iff_le_coe.mp hx⟩
    · rintro ⟨h0,hx⟩
      exact ⟨Real.toNNReal_le_iff_le_coe.mpr hx,h0⟩
  have h2 : Real.toNNReal ⁻¹' Ioc a b ∩ Ici 0 = Ioc (a : Real) (b : Real) := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_Ioc,mem_Ici]
    constructor
    · rintro ⟨⟨h1,h2⟩,h0⟩
      exact ⟨by rw [← Real.coe_toNNReal x h0]; exact_mod_cast h1, Real.toNNReal_le_iff_le_coe.mp h2⟩
    · rintro ⟨h1,h2⟩
      have h0 : 0 ≤ x := (NNReal.coe_nonneg a).trans h1.le
      exact ⟨⟨by exact_mod_cast (show (a : Real) < (x.toNNReal : Real) from by simpa [Real.coe_toNNReal x h0] using h1),Real.toNNReal_le_iff_le_coe.mpr h2⟩,h0⟩
  rw [h1,h2,Real.volume_Icc,Real.volume_Ioc,sub_zero]
  exact ⟨rfl,rfl⟩
