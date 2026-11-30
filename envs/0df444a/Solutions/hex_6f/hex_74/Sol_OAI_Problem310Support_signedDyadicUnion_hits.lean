-- Prove2me | solution 1 for OAI.Problem310Support.signedDyadicUnion_hits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-16T07:13:17.930419+00:00
-- url     : https://prove2.me/submissions/b152c44e-af8d-4d40-8f94-a627fc1865a5

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/DyadicAvoidance/GlobalFromPeriodic.lean:L76-L103
-- (upload_full_project.md Phase 4): solution for node OAI.Problem310Support.signedDyadicUnion_hits. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_d8.hex_a0.Def_DyadicAvoidance
import Definitions.hex_5c.hex_91.Def_OAI_MeasureTheory_DyadicAvoidance_PeriodicBasic
import Definitions.hex_74.hex_80.Def_OAI_MeasureTheory_DyadicAvoidance_GridSeparation
import Definitions.hex_48.hex_d5.Def_OAI_MeasureTheory_DyadicAvoidance_FiniteTableModel
import Definitions.hex_0f.hex_2a.Def_OAI_MeasureTheory_DyadicAvoidance_OrderedRouting
import Definitions.hex_4c.hex_0b.Def_OAI_MeasureTheory_DyadicAvoidance_RoutingPath
import Definitions.hex_67.hex_1d.Def_OAI_MeasureTheory_DyadicAvoidance_CenterRouteExposure
import Definitions.hex_63.hex_75.Def_OAI_MeasureTheory_DyadicAvoidance_ExceptionalCenters
import Definitions.hex_a0.hex_a6.Def_OAI_MeasureTheory_DyadicAvoidance_CenterFailureBound
import Definitions.hex_32.hex_ba.Def_OAI_MeasureTheory_DyadicAvoidance_FirstDefault
import Definitions.hex_9e.hex_6e.Def_OAI_MeasureTheory_DyadicAvoidance_ConcreteLabelMeasures
import Definitions.hex_1d.hex_e7.Def_OAI_MeasureTheory_DyadicAvoidance_CenterFirstDefault
import Definitions.hex_da.hex_73.Def_OAI_MeasureTheory_DyadicAvoidance_RandomSetDensity
import Definitions.hex_0b.hex_38.Def_OAI_MeasureTheory_DyadicAvoidance_RoutedSetDensity
import Definitions.hex_c6.hex_c9.Def_OAI_MeasureTheory_DyadicAvoidance_RoutedExposure
import Definitions.hex_7a.hex_1f.Def_OAI_MeasureTheory_DyadicAvoidance_FirstDefaultSelection
import Definitions.hex_e2.hex_d7.Def_OAI_MeasureTheory_DyadicAvoidance_FiniteLocalPredicate
import Definitions.hex_95.hex_54.Def_OAI_MeasureTheory_DyadicAvoidance_WindowData
import Definitions.hex_50.hex_23.Def_OAI_MeasureTheory_DyadicAvoidance_WindowTableModel
import Definitions.hex_b8.hex_46.Def_OAI_MeasureTheory_DyadicAvoidance_StableRoutingBridge
import Definitions.hex_76.hex_61.Def_OAI_MeasureTheory_DyadicAvoidance_WindowExceptionalTransfer
import Definitions.hex_0c.hex_55.Def_OAI_MeasureTheory_DyadicAvoidance_TrialAddresses
import Definitions.hex_19.hex_0e.Def_OAI_MeasureTheory_DyadicAvoidance_WindowTrialAddresses
import Definitions.hex_03.hex_6f.Def_OAI_MeasureTheory_DyadicAvoidance_ConcreteWindowAtom
import Definitions.hex_20.hex_07.Def_OAI_MeasureTheory_DyadicAvoidance_PeriodicEnvelope
import Definitions.hex_d2.hex_8c.Def_OAI_MeasureTheory_DyadicAvoidance_GlobalFromPeriodic
import Theorems.hex_77.hex_8f.Thm_OAI_Problem310Support_positive_scale_normalization

-- ---- from OAI.MeasureTheory.DyadicAvoidance.GlobalFromPeriodic ----
namespace OAI

noncomputable section

open Set MeasureTheory

namespace Problem310Support

theorem signedDyadicUnion_neg {H : ℕ → Set ℝ} {x : ℝ}
    (hx : x ∈ signedDyadicUnion H) : -x ∈ signedDyadicUnion H := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  rcases hj with hj | hj
  · right
    simpa only [mem_ofPred_eq, mul_neg, neg_neg] using hj
  · left
    simpa only [mem_ofPred_eq, mul_neg] using hj

/-- The full signed-scale hitting property is a purely algebraic consequence
of a normalized hitting set at every dyadic magnification. -/
theorem signedDyadicUnion_hits {H : ℕ → Set ℝ}
    (hH : ∀ j (x t : ℝ), t ∈ Icc (1 : ℝ) 2 →
      ∃ n : ℕ, 1 ≤ n ∧ x + t * ((2 : ℝ)⁻¹ ^ n) ∈ H j) :
    ∀ x s : ℝ, s ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧
      x + s * ((2 : ℝ)⁻¹ ^ n) ∈ signedDyadicUnion H := by
  have hpos : ∀ x s : ℝ, 0 < s → ∃ n : ℕ, 1 ≤ n ∧
      x + s * ((2 : ℝ)⁻¹ ^ n) ∈ signedDyadicUnion H := by
    intro x s hs
    obtain ⟨j, m, hscale⟩ := positive_scale_normalization hs
    obtain ⟨n, hn, hhit⟩ := hH j ((2 : ℝ) ^ j * x)
      (s * (2 : ℝ) ^ j * ((2 : ℝ)⁻¹ ^ m)) hscale
    refine ⟨m + n, by omega, mem_iUnion.mpr ⟨j, Or.inl ?_⟩⟩
    change (2 : ℝ) ^ j * (x + s * ((2 : ℝ)⁻¹ ^ (m + n))) ∈ H j
    have heq : (2 : ℝ) ^ j * (x + s * ((2 : ℝ)⁻¹ ^ (m + n))) =
        (2 : ℝ) ^ j * x +
          (s * (2 : ℝ) ^ j * ((2 : ℝ)⁻¹ ^ m)) * ((2 : ℝ)⁻¹ ^ n) := by
      rw [pow_add]
      ring
    rwa [heq]
  intro x s hs
  rcases lt_or_gt_of_ne hs with hs | hs
  · obtain ⟨n, hn, hhit⟩ := hpos (-x) (-s) (neg_pos.mpr hs)
    refine ⟨n, hn, ?_⟩
    have := signedDyadicUnion_neg hhit
    simpa only [neg_add, neg_neg, neg_mul] using this
  · exact hpos x s hs

end Problem310Support

end

end OAI

-- ---- platform node ----
open OAI OAI.Problem310Support
open Set MeasureTheory


theorem solution : type_of% @_root_.OAI.Problem310Support.signedDyadicUnion_hits := @_root_.OAI.Problem310Support.signedDyadicUnion_hits
