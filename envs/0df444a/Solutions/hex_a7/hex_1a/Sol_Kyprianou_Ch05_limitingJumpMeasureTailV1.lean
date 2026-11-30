-- Prove2me | solution 1 for Kyprianou.Ch05.limitingJumpMeasureTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:35:04.196719+00:00
-- url     : https://prove2.me/submissions/1de11ad2-8d37-41b3-a601-636a4add1be1

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
/-- Evaluate the pushforward on a joint upper-tail rectangle. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (a b : Real) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Measure.map (fun p : Real × Real => (p.2-p.1,p.1))
      ((volume.prod Pi).restrict {p : Real × Real | 0 < p.1 ∧ p.1 < p.2}))
      (Ioi a ×ˢ Ioi b) =
      ∫⁻ y in Ici (0 : Real), (if b < y then Pi (Ioi (a+y)) else 0) ∂volume := by
  classical
  let C : Set (Real × Real) := {p | 0 < p.1 ∧ p.1 < p.2}
  let T : Real × Real → Real × Real := fun p => (p.2-p.1,p.1)
  have hC : MeasurableSet C :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hT : Measurable T := by dsimp [T]; fun_prop
  change (Measure.map T ((volume.prod Pi).restrict C)) (Ioi a ×ˢ Ioi b) = _
  rw [Measure.map_apply hT (measurableSet_Ioi.prod measurableSet_Ioi),
    Measure.restrict_apply (hT (measurableSet_Ioi.prod measurableSet_Ioi)),
    Measure.prod_apply ((hT (measurableSet_Ioi.prod measurableSet_Ioi)).inter hC),
    ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro y
  by_cases hy : b < y
  · have hy0 : 0 < y := hb.trans_lt hy
    rw [indicator_of_mem (show y ∈ Ici (0 : Real) from hy0.le),if_pos hy]
    congr 1
    ext z
    change ((a < z-y ∧ b < y) ∧ 0 < y ∧ y < z) ↔ a+y < z
    constructor
    · intro h
      linarith [h.1.1]
    · intro h
      exact ⟨⟨by linarith,hy⟩,hy0,by linarith⟩
  · have he : Prod.mk y ⁻¹' (T ⁻¹' (Ioi a ×ˢ Ioi b) ∩ C) = ∅ := by
      ext z
      change ((a < z-y ∧ b < y) ∧ 0 < y ∧ y < z) ↔ z ∈ (∅ : Set Real)
      simp [hy]
    rw [he,measure_empty]
    by_cases hy0 : y ∈ Ici (0 : Real) <;> simp [hy0, hy]
