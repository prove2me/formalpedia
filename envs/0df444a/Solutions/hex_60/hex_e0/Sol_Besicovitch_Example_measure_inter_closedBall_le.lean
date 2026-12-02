-- Prove2me | solution 1 for Besicovitch.Example.measure_inter_closedBall_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:46.322412+00:00
-- url     : https://prove2.me/submissions/c7523f33-2c3d-4367-af5d-9e7fd949d4de

module
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Theorems.hex_02.hex_cf.Thm_Besicovitch_Example_margin_pos
public import Theorems.hex_95.hex_fc.Thm_Besicovitch_Example_not_both_sides


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ≥0} {A : Set ℝ}
    (hg : LipschitzOnWith L besicovitchFun A) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} {i : ℤ}
    (hx : |x - gridPoint n i| < margin L n) :
    volume (A ∩ Metric.closedBall x (2 * margin L n)) ≤
      ENNReal.ofReal (3 * margin L n) := by
  set m := margin L n with hm
  set p := gridPoint n i with hp
  have hmpos : 0 < m := margin_pos L.coe_nonneg hn
  have hball : Metric.closedBall x (2 * m) = Icc (x - 2 * m) (x + 2 * m) := by
    rw [Real.closedBall_eq_Icc]
  -- one of the two sides of `p` misses `A`
  have hside : A ∩ Ioo (p - m) p = ∅ ∨ A ∩ Ico p (p + m) = ∅ := by
    by_contra hcon
    rw [not_or, ← Ne, ← Ne, ← Set.nonempty_iff_ne_empty,
      ← Set.nonempty_iff_ne_empty] at hcon
    obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := hcon
    exact not_both_sides hg hn i hy.1 hz.1 hy.2 hz.2
  rw [abs_lt] at hx
  -- in either case a set `J` of measure `m` inside the ball misses `A`
  obtain ⟨J, hJmeas, hJvol, hJsub, hJdisj⟩ :
      ∃ J : Set ℝ, MeasurableSet J ∧ volume J = ENNReal.ofReal m ∧
        J ⊆ Metric.closedBall x (2 * m) ∧ Disjoint A J := by
    rcases hside with h | h
    · refine ⟨Ioo (p - m) p, measurableSet_Ioo, ?_, ?_, ?_⟩
      · rw [Real.volume_Ioo]; congr 1; ring
      · rw [hball]; rintro y ⟨hy1, hy2⟩; constructor <;> [linarith; linarith]
      · rw [Set.disjoint_iff_inter_eq_empty]; exact h
    · refine ⟨Ico p (p + m), measurableSet_Ico, ?_, ?_, ?_⟩
      · rw [Real.volume_Ico]; congr 1; ring
      · rw [hball]; rintro y ⟨hy1, hy2⟩; constructor <;> [linarith; linarith]
      · rw [Set.disjoint_iff_inter_eq_empty]; exact h
  -- so `A ∩ ball` and `J` are disjoint subsets of the ball
  have hunion : volume (A ∩ Metric.closedBall x (2 * m)) + volume J ≤
      volume (Metric.closedBall x (2 * m)) := by
    rw [← measure_union (hJdisj.mono_left inter_subset_left) hJmeas]
    exact measure_mono (union_subset inter_subset_right hJsub)
  rw [hJvol, Real.volume_closedBall] at hunion
  have hcalc : ENNReal.ofReal (2 * (2 * m)) = ENNReal.ofReal (3 * m) + ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_add (by positivity) hmpos.le]; congr 1; ring
  rw [hcalc] at hunion
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hunion
end Besicovitch.Example
