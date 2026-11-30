-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneMarkedCrossingSumExtraV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:39:58.591204+00:00
-- url     : https://prove2.me/submissions/900f9d3f-3505-41e4-8394-ba7990274314

import Theorems.hex_4c.hex_a8.Thm_Kyprianou_Ch05_monotoneMarkedCrossingClockUniqueV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    (f : NNReal → ℝ) (hm : Monotone f) (x η : ℝ) (A B : Set ℝ)
    (M : NNReal → Prop) (u : ENNReal)
    (hu : u = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t})) :
    let D (t : NNReal) := 0 < t ∧ f t > x ∧ Function.leftLim f t ∈ Icc (0 : ℝ) x ∧
      f t-x ∈ A ∧ x-Function.leftLim f t ∈ B ∧ M t
    (if D u.toNNReal ∧ u ≠ ⊤ then ENNReal.ofReal (Real.exp (-η*u.toReal)) else 0) =
      ∑' t : NNReal, if D t then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0 := by
  dsimp only
  let D (t : NNReal) := 0 < t ∧ f t > x ∧ Function.leftLim f t ∈ Icc (0 : ℝ) x ∧
    f t-x ∈ A ∧ x-Function.leftLim f t ∈ B ∧ M t
  have hc (t : NNReal) (ht : D t) : u = (t : ENNReal) :=
    hu.trans (monotoneMarkedCrossingClockUniqueV1 f hm x t ht.1 ht.2.1 ht.2.2.1.2)
  have hz (t : NNReal) (ht : t ≠ u.toNNReal) :
      (if D t then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0) = 0 := by
    have hn : ¬ D t := fun hd => ht (by rw [hc t hd]; simp)
    rw [if_neg hn]
  change (if D u.toNNReal ∧ u ≠ ⊤ then _ else 0) = ∑' t : NNReal,
    if D t then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0
  rw [tsum_eq_single u.toNNReal hz]
  by_cases hd : D u.toNNReal
  · have hf : u ≠ ⊤ := by rw [hc _ hd]; exact ENNReal.coe_ne_top
    rw [if_pos ⟨hd,hf⟩,if_pos hd,ENNReal.coe_toNNReal_eq_toReal]
  · simp [hd]
