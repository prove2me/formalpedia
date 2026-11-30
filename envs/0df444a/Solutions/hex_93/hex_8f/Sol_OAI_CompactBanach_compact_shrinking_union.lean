-- Prove2me | solution 1 for OAI.CompactBanach.compact_shrinking_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T07:31:24.071541+00:00
-- url     : https://prove2.me/submissions/a10e785c-53cc-419b-ad2d-31f05efeeaf7

-- Generated from openai/math@1581d4c lean/OAI/Geometry/DoublingHilbert/CompactUnion.lean:L10-L38
-- (upload_full_project.md Phase 4): solution for node OAI.CompactBanach.compact_shrinking_union. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_49.hex_70.Def_CompactBanach
import Definitions.hex_84.hex_fe.Def_OAI_Geometry_DoublingHilbert_Construction
import Definitions.hex_1b.hex_d0.Def_OAI_Geometry_DoublingHilbert_Derivatives
import Definitions.hex_05.hex_7c.Def_OAI_Geometry_DoublingHilbert_Integration
import Definitions.hex_f2.hex_5f.Def_OAI_Geometry_DoublingHilbert_Rectangles
import Definitions.hex_7e.hex_e8.Def_OAI_Geometry_DoublingHilbert_Grids
import Definitions.hex_c3.hex_bb.Def_OAI_Geometry_DoublingHilbert_SelectedSheets
import Definitions.hex_22.hex_1d.Def_OAI_Geometry_DoublingHilbert_Energy
import Definitions.hex_68.hex_8c.Def_OAI_Geometry_DoublingHilbert_Crossings
import Definitions.hex_19.hex_1c.Def_OAI_Geometry_DoublingHilbert_Doubling
import Definitions.hex_65.hex_10.Def_OAI_Geometry_DoublingHilbert_CoordinateSupport
import Definitions.hex_a1.hex_b0.Def_OAI_Geometry_DoublingHilbert_CoordinateMap
import Definitions.hex_7e.hex_f3.Def_OAI_Geometry_DoublingHilbert_IntrinsicCovers

-- ---- from OAI.Geometry.DoublingHilbert.CompactUnion ----
namespace OAI

open Set Metric
open scoped BigOperators
noncomputable section
namespace CompactBanach

theorem compact_shrinking_union {B : Type*} [MetricSpace B]
    (o : B) (C : ℕ → Finset B)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ z ∈ C j, dist z o < ε) :
    IsCompact ({o} ∪ ⋃ j : ℕ, (C j : Set B)) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (by simp : o ∈ {o} ∪ ⋃ j : ℕ, (C j : Set B)))
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp (hU i₀) o hi₀
  obtain ⟨N, hN⟩ := hsmall ε hε
  let F : Finset B := (Finset.range N).biUnion C
  have hFK : (F : Set B) ⊆ {o} ∪ ⋃ j : ℕ, (C j : Set B) := by
    intro z hz
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hz
    exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
  obtain ⟨t, ht⟩ := F.finite_toSet.isCompact.elim_finite_subcover U hU (hFK.trans hcov)
  refine ⟨insert i₀ t, ?_⟩
  intro z hz
  rcases hz with hz | hz
  · rcases Set.mem_singleton_iff.mp hz with rfl
    exact mem_iUnion.mpr ⟨i₀, mem_iUnion.mpr ⟨by simp, hi₀⟩⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    by_cases hjN : j < N
    · have hzF : z ∈ F := Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjN, hj⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hzF)
      obtain ⟨hit, hzi⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_insert_of_mem hit, hzi⟩⟩
    · have hzi : z ∈ U i₀ := hεU (hN j (by omega) z hj)
      exact mem_iUnion.mpr ⟨i₀, mem_iUnion.mpr ⟨by simp, hzi⟩⟩

end CompactBanach
end

end OAI

-- ---- platform node ----
open OAI OAI.CompactBanach
open Set Metric
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.CompactBanach.compact_shrinking_union := @_root_.OAI.CompactBanach.compact_shrinking_union
