-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.affine_reflected_whole_levy_future
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:52:12.032484+00:00
-- url     : https://prove2.me/submissions/4e3b85dd-7d89-47f5-a0b8-847d73702b01

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D : Type*} [MeasurableSpace D] (P : Measure D)
    (X : ℝ≥0 → D → ℝ) (hX : ∀ t, Measurable (X t))
    (a : ℝ≥0) (x : ℝ)
    (hI : IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : P.map (fun w t => X (a+t) w - X a w) = P.map (fun w t => X t w)) :
    IndepFun (fun w t => x - X (min t a) w)
      (fun w t => (x - X (a+t) w) - (x - X a w)) P ∧
    P.map (fun w t => (x - X (a+t) w) - (x - X a w)) = P.map (fun w t => - X t w) := by
  let pre (w : D) (t : ℝ≥0) := X (min t a) w
  let inc (w : D) (t : ℝ≥0) := X (a+t) w - X a w
  let f (z : ℝ≥0 → ℝ) (t : ℝ≥0) := x-z t
  let g (z : ℝ≥0 → ℝ) (t : ℝ≥0) := -z t
  have hf : Measurable f := measurable_pi_lambda _ fun t => measurable_const.sub (measurable_pi_apply t)
  have hg : Measurable g := measurable_pi_lambda _ fun t => (measurable_pi_apply t).neg
  have hEq : (fun w t => (x-X (a+t) w)-(x-X a w)) = g ∘ inc := by
    funext w t
    change x-X (a+t) w-(x-X a w) = -(X (a+t) w-X a w)
    ring
  rw [hEq]
  refine ⟨hI.comp hf hg,?_⟩
  have hi : Measurable inc := measurable_pi_lambda _ fun t => (hX (a+t)).sub (hX a)
  change P.map (g ∘ inc) = P.map (g ∘ fun w t => X t w)
  rw [← Measure.map_map hg hi,← Measure.map_map hg (measurable_pi_lambda _ hX),hFuture]

