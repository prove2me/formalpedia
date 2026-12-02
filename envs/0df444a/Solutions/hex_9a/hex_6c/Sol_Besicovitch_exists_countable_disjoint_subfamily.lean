-- Prove2me | solution 1 for Besicovitch.exists_countable_disjoint_subfamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:40.002846+00:00
-- url     : https://prove2.me/submissions/3317fdfe-9f36-4da1-8540-b9035b969751

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Algebra.Module.PerfectSpace
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection

set_option autoImplicit false
@[expose] public section
public section
open Bornology Set
open Besicovitch
variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X] [PerfectSpace X]
namespace Besicovitch
theorem _root_.solution
    (family : Set (Set X))
    (hopen : ∀ V ∈ family, IsOpen V)
    (hnonempty : ∀ V ∈ family, V.Nonempty)
    (hbounded : ∀ V ∈ family, IsBounded V)
    (R : ℝ) (hdiam : ∀ V ∈ family, Metric.diam V ≤ R) :
    ∃ chosen ⊆ family, chosen.PairwiseDisjoint id ∧ chosen.Countable ∧
      ∀ V ∈ family, ∃ W ∈ chosen,
        (V ∩ W).Nonempty ∧ Metric.diam V < 2 * Metric.diam W := by
  obtain ⟨chosen, hchosen, hdisjoint, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement id family Metric.diam (3 / 2)
      (by norm_num) (fun _ _ ↦ Metric.diam_nonneg) R hdiam hnonempty
  refine ⟨chosen, hchosen, hdisjoint, ?_, fun V hV ↦ ?_⟩
  · exact hdisjoint.countable_of_isOpen
      (fun W hW ↦ hopen W (hchosen hW)) (fun W hW ↦ hnonempty W (hchosen hW))
  obtain ⟨W, hW, hVW, hscale⟩ := hcover V hV
  refine ⟨W, hW, hVW, ?_⟩
  have hW_nontrivial : W.Nontrivial := by
    obtain ⟨x, hx⟩ := hnonempty W (hchosen hW)
    obtain ⟨y, hy, hyx⟩ :=
      preperfect_iff_nhds.mp (hopen W (hchosen hW)).preperfect x hx univ (by simp)
    exact nontrivial_of_mem_mem_ne hx hy.2 hyx.symm
  have hW_diam : 0 < Metric.diam W := Metric.diam_pos hW_nontrivial (hbounded W (hchosen hW))
  norm_num at hscale ⊢
  linarith
end Besicovitch
