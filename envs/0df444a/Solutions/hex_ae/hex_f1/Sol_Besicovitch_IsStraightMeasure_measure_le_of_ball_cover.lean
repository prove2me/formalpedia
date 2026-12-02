-- Prove2me | solution 1 for Besicovitch.IsStraightMeasure.measure_le_of_ball_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:38.801223+00:00
-- url     : https://prove2.me/submissions/f9bd4bcd-20f5-4f44-8159-19ca5c91ec15

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
public import Theorems.hex_39.hex_81.Thm_Besicovitch_IsStraightMeasure_measure_closedBall_le

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable [SecondCountableTopology X]
namespace Besicovitch
namespace IsStraightMeasure
theorem _root_.solution {mu nu : Measure X}
    (hmu : IsStraightMeasure mu) {s U : Set X} {k : ℝ} (hk : 0 < k)
    (hballs : ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      Metric.closedBall x r ⊆ U ∧ ENNReal.ofReal (k * r) ≤ nu (Metric.closedBall x r)) :
    mu s ≤ ENNReal.ofReal (10 / k) * nu U := by
  classical
  choose r hr hr1 hrU hrmass using fun x : s ↦ hballs x x.property
  obtain ⟨u, -, hdisjoint, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (univ : Set s) (fun x ↦ (x : X)) r 1 (fun x _ ↦ hr1 x) 5 (by norm_num)
  have hcountable : u.Countable :=
    hdisjoint.countable_of_nonempty_interior fun x _ ↦
      (Metric.nonempty_ball.mpr (hr x)).mono Metric.ball_subset_interior_closedBall
  letI : Countable u := hcountable.to_subtype
  have hscover : s ⊆ ⋃ x : u, Metric.closedBall (x : X) (5 * r x) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover ⟨x, hx⟩ (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy (Metric.mem_closedBall_self (hr ⟨x, hx⟩).le)⟩
  have hmass (x : u) : mu (Metric.closedBall (x : X) (5 * r x)) ≤
      ENNReal.ofReal (10 / k) * nu (Metric.closedBall (x : X) (r x)) := by
    calc
      mu (Metric.closedBall (x : X) (5 * r x)) ≤
          ENNReal.ofReal (2 * (5 * r x)) := hmu.measure_closedBall_le _ _
      _ = ENNReal.ofReal (10 / k) * ENNReal.ofReal (k * r x) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 10 / k)]
        congr 1
        field_simp
        ring
      _ ≤ ENNReal.ofReal (10 / k) * nu (Metric.closedBall (x : X) (r x)) := by
        gcongr
        exact hrmass x
  have hdisjoint' : Pairwise fun x y : u ↦
      Disjoint (Metric.closedBall (x : X) (r x)) (Metric.closedBall (y : X) (r y)) :=
    hdisjoint.subtype
  calc
    mu s ≤ mu (⋃ x : u, Metric.closedBall (x : X) (5 * r x)) := measure_mono hscover
    _ ≤ ∑' x : u, mu (Metric.closedBall (x : X) (5 * r x)) := measure_iUnion_le _
    _ ≤ ∑' x : u, ENNReal.ofReal (10 / k) *
        nu (Metric.closedBall (x : X) (r x)) := ENNReal.tsum_le_tsum hmass
    _ = ENNReal.ofReal (10 / k) *
        nu (⋃ x : u, Metric.closedBall (x : X) (r x)) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hdisjoint' (fun _ ↦ measurableSet_closedBall)]
    _ ≤ ENNReal.ofReal (10 / k) * nu U := by
      gcongr
      exact iUnion_subset fun x ↦ hrU x
end IsStraightMeasure
end Besicovitch
