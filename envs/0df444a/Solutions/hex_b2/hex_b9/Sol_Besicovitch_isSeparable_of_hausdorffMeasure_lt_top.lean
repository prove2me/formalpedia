-- Prove2me | solution 1 for Besicovitch.isSeparable_of_hausdorffMeasure_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:04.730654+00:00
-- url     : https://prove2.me/submissions/56426801-8ca2-4eba-9e1f-4153229126d7

module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_79.hex_1e.Def_Besicovitch_Measure_HausdorffSeparable
public import Theorems.hex_2c.hex_14.Thm_Besicovitch_exists_small_diameter_cover_of_hausdorffMeasure_lt_top

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {s : Set X} (hs : μH[1] s < ∞) :
    IsSeparable s := by
  classical
  by_cases hsne : s.Nonempty
  · letI : Nonempty X := hsne.to_subtype.map Subtype.val
    have hc (n : ℕ) := exists_small_diameter_cover_of_hausdorffMeasure_lt_top
      hs (by positivity : 0 < 1 / (n + 1 : ℝ))
    choose t ht hdiam using hc
    let p (n m : ℕ) : X :=
      if h : (t n m).Nonempty then h.some else Classical.choice ‹Nonempty X›
    refine ⟨range (Function.uncurry p), countable_range _, ?_⟩
    intro x hx
    apply Metric.mem_closure_iff.mpr
    intro epsilon hepsilon
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hepsilon
    obtain ⟨m, hm⟩ := mem_iUnion.mp (ht n hx)
    have hnonempty : (t n m).Nonempty := ⟨x, hm⟩
    have hp : p n m ∈ t n m := by
      simpa only [p, dif_pos hnonempty] using hnonempty.some_mem
    refine ⟨p n m, ⟨(n, m), rfl⟩, ?_⟩
    have hed := (Metric.edist_le_ediam_of_mem hm hp).trans (hdiam n m)
    have hd : dist x (p n m) ≤ 1 / (n + 1 : ℝ) := by
      simpa only [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity :
        0 ≤ 1 / (n + 1 : ℝ))] using hed
    exact hd.trans_lt hn
  · rw [not_nonempty_iff_eq_empty.mp hsne]
    exact countable_empty.isSeparable
end Besicovitch
