-- Prove2me | solution 1 for quintupleRectangleMarkLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:49:41.241153+00:00
-- url     : https://prove2.me/submissions/f87b8742-225a-46cb-a98f-54b37f18618e

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem solution
    (Pi : Measure ℝ) (t g : NNReal) (x high left : ℝ)
    (At As : Set NNReal) (Au Av Ay : Set ℝ) (hu : MeasurableSet Au) :
    let d := high - left
    let v := x - high + d
    (∫⁻ z : ℝ, if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
        (x - high) ∈ Ay ∧ v ∈ Av ∧ 0 < z - v ∧ z - v ∈ Au then (1 : ENNReal) else 0 ∂Pi) =
      if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
        (x - high) ∈ Ay ∧ v ∈ Av then Pi {z | 0 < z - v ∧ z - v ∈ Au} else 0 := by
  dsimp only
  let v := x - high + (high - left)
  let A : Prop := (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ high - left ∧
      (x - high) ∈ Ay ∧ v ∈ Av
  let B : Set ℝ := {z | 0 < z - v ∧ z - v ∈ Au}
  have hm : MeasurableSet B := by
    exact (measurableSet_lt measurable_const (measurable_id.sub_const v)).inter
      (hu.preimage (measurable_id.sub_const v))
  change (∫⁻ z, if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ high - left ∧
    (x - high) ∈ Ay ∧ v ∈ Av ∧ 0 < z - v ∧ z - v ∈ Au then (1 : ENNReal) else 0 ∂Pi) =
      if A then Pi B else 0
  have heq (z : ℝ) : ((t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ high - left ∧
      (x - high) ∈ Ay ∧ v ∈ Av ∧ 0 < z - v ∧ z - v ∈ Au) ↔ A ∧ z ∈ B := by
    dsimp [A,B]
    tauto
  simp_rw [heq]
  by_cases ha : A
  · simp only [ha, if_true, true_and]
    rw [← lintegral_indicator_one hm]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ B
    · simp [hz]
    · simp [hz]
  · simp [ha]

