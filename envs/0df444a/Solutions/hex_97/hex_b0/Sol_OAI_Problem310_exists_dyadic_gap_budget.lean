-- Prove2me | solution 1 for OAI.Problem310.exists_dyadic_gap_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-16T07:26:40.801386+00:00
-- url     : https://prove2.me/submissions/8c1db16a-2472-4298-9b0e-905f327a8a56

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/DyadicAvoidance/GridStability.lean:L120-L135
-- (upload_full_project.md Phase 4): solution for node OAI.Problem310.exists_dyadic_gap_budget. The node keeps its source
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
import Definitions.hex_4d.hex_0f.Def_OAI_MeasureTheory_DyadicAvoidance_GridGeometry
import Definitions.hex_b3.hex_fe.Def_OAI_MeasureTheory_DyadicAvoidance_GridMeasure
import Definitions.hex_74.hex_b8.Def_OAI_MeasureTheory_DyadicAvoidance_GridStability

-- ---- from OAI.MeasureTheory.DyadicAvoidance.GridStability ----
namespace OAI

universe u_ι

noncomputable section
namespace Problem310
open MeasureTheory Set

/-- Any prescribed finite number of stability conditions has arbitrarily small
exceptional density once the unused gap is sufficiently long. -/
theorem exists_dyadic_gap_budget (K : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ g : ℕ, 2 ≤ g ∧ (K : ℝ) * (4 * ((2 : ℝ)⁻¹) ^ g) < p := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < p / (4 * (K + 1 : ℝ)) by positivity)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨n + 2, by omega, ?_⟩
  have hpow := pow_right_anti₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (show n ≤ n + 2 by omega)
  change (2 : ℝ)⁻¹ ^ (n + 2) ≤ (2 : ℝ)⁻¹ ^ n at hpow
  have hden : 0 < 4 * (K + 1 : ℝ) := by positivity
  have hlt := (lt_div_iff₀ hden).mp hn
  have hk : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hnonneg : 0 ≤ ((2 : ℝ)⁻¹) ^ (n + 2) := by positivity
  nlinarith

end Problem310

end

end OAI

-- ---- platform node ----
open OAI OAI.Problem310
open MeasureTheory Set


theorem solution : type_of% @_root_.OAI.Problem310.exists_dyadic_gap_budget := @_root_.OAI.Problem310.exists_dyadic_gap_budget
