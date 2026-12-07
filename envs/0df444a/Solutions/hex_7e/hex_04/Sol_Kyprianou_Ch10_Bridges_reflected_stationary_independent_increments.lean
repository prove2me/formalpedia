-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reflected_stationary_independent_increments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:12:27.937328+00:00
-- url     : https://prove2.me/submissions/afeb7a73-995a-43b9-939e-c0d84778b767

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.IdentDistrib

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : ℝ) (s t : Time) (hst : s ≤ t) :
    let Z := fun r w => X.path 0 w - X.path r w
    Indep (MeasurableSpace.comap (fun w => Z t w - Z s w) inferInstance)
        (levyNaturalPast X s) (X.law x) ∧
      IdentDistrib (fun w => Z t w - Z s w) (Z (t-s)) (X.law x) (X.law x) := by
  let Z := fun r w => X.path 0 w - X.path r w
  let A := fun w => X.path t w - X.path s w
  let B := fun w => X.path (t-s) w - X.path 0 w
  let J := fun w => Z t w - Z s w
  let N := fun y : ℝ => -y
  have hN : Measurable N := measurable_id.neg
  have hA : Measurable A := (X.coordinate_measurable t).sub (X.coordinate_measurable s)
  have hB : Measurable B := (X.coordinate_measurable _).sub (X.coordinate_measurable 0)
  have hJ : J = N ∘ A := by funext w; dsimp [J,N,A,Z]; ring
  have hComp : A = N ∘ J := by funext w; dsimp [J,N,A,Z]; ring
  have hZ : Z (t-s) = N ∘ B := by funext w; dsimp [Z,N,B]; ring
  have hMA := hX.2.1 x s (t-s)
  rw [add_tsub_cancel_of_le hst] at hMA
  have hMB := hX.2.1 x 0 (t-s)
  rw [zero_add] at hMB
  have hI : Indep (levyNaturalPast X s) (MeasurableSpace.comap A inferInstance) (X.law x) := by
    have h := hX.2.2 x s (t-s)
    rwa [add_tsub_cancel_of_le hst] at h
  have hC : MeasurableSpace.comap J (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.comap A (inferInstance : MeasurableSpace ℝ) := le_antisymm
    (MeasurableSpace.comap_le_comap_of_eq_comp N hN hJ)
    (MeasurableSpace.comap_le_comap_of_eq_comp N hN hComp)
  change Indep (MeasurableSpace.comap J inferInstance) (levyNaturalPast X s) (X.law x) ∧
    IdentDistrib J (Z (t-s)) (X.law x) (X.law x)
  exact ⟨by rw [hC]; exact hI.symm,
    by rw [hJ,hZ]; exact (IdentDistrib.mk hA.aemeasurable hB.aemeasurable (hMA.trans hMB.symm)).comp hN⟩
