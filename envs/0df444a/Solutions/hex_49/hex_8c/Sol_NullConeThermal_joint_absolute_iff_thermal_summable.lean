-- Prove2me | solution 1 for NullConeThermal.joint_absolute_iff_thermal_summable
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:13:28.129069+00:00
-- url     : https://prove2.me/submissions/708e1389-d3b3-4124-ad58-23d568d191d8

import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

theorem solution {ι κ : Type*} (w : ι → ℝ) (a : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (diamond : Summable (fun j => |a j|))
    (nonzero : ∃ j, a j ≠ 0) :
    Summable (fun x : ι × κ => |w x.1 * a x.2|) ↔ Summable w := by
  constructor
  · intro joint
    obtain ⟨j, hj⟩ := nonzero
    have row := joint.comp_injective (show Function.Injective (fun i : ι => (i, j)) from
      fun x y h => congrArg Prod.fst h)
    change Summable (fun i => |w i * a j|) at row
    have weighted : Summable (fun i => w i * |a j|) := by
      simpa only [abs_mul, abs_of_nonneg (hw _)] using row
    exact (summable_mul_right_iff (abs_ne_zero.mpr hj)).mp weighted
  · intro thermal
    have joint := thermal.mul_of_nonneg diamond hw (fun j => abs_nonneg (a j))
    simpa only [abs_mul, abs_of_nonneg (hw _)] using joint
