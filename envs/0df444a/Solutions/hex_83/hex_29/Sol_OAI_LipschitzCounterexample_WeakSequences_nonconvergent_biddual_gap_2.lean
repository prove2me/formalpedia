-- Prove2me | solution 2 for OAI.LipschitzCounterexample.WeakSequences.nonconvergent_biddual_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T22:38:25.000243+00:00
-- url     : https://prove2.me/submissions/80abead2-7e57-4a59-a4a5-bcedd01737ae

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/BidualSeparation.lean:L89-L111
-- (upload_full_project.md Phase 4): solution for node OAI.LipschitzCounterexample.WeakSequences.nonconvergent_biddual_gap. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates
import Definitions.hex_fc.hex_18.Def_OAI_Analysis_LipschitzEquivalence_SlowAngles
import Definitions.hex_2f.hex_23.Def_OAI_Analysis_LipschitzEquivalence_RotatingStages
import Definitions.hex_a1.hex_b6.Def_OAI_Analysis_LipschitzEquivalence_HilbertBijection
import Definitions.hex_1c.hex_3d.Def_OAI_Analysis_LipschitzEquivalence_LocalOrthogonality
import Definitions.hex_f9.hex_5c.Def_OAI_Analysis_LipschitzEquivalence_SeparableCoordinates
import Definitions.hex_cc.hex_7f.Def_OAI_Analysis_LipschitzEquivalence_LocalLipschitz
import Definitions.hex_c7.hex_18.Def_OAI_Analysis_LipschitzEquivalence_CompactLipschitz
import Definitions.hex_3d.hex_7d.Def_OAI_Analysis_LipschitzEquivalence_CompactLocalization
import Definitions.hex_28.hex_5a.Def_OAI_Analysis_LipschitzEquivalence_CompleteContinuity
import Definitions.hex_84.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_SupportedDuality
import Definitions.hex_c3.hex_17.Def_OAI_Analysis_LipschitzEquivalence_Multipliers
import Definitions.hex_01.hex_95.Def_OAI_Analysis_LipschitzEquivalence_FiniteReduction
import Definitions.hex_35.hex_37.Def_OAI_Analysis_LipschitzEquivalence_FiniteMultipliers
import Definitions.hex_6d.hex_45.Def_OAI_Analysis_LipschitzEquivalence_CompactSupports
import Definitions.hex_95.hex_54.Def_OAI_Analysis_LipschitzEquivalence_CompactReduction
import Definitions.hex_70.hex_16.Def_OAI_Analysis_LipschitzEquivalence_CauchyReduction
import Definitions.hex_8f.hex_c1.Def_OAI_Analysis_LipschitzEquivalence_HilbertBlocks
import Definitions.hex_a8.hex_a9.Def_OAI_Analysis_LipschitzEquivalence_SmoothHilbert
import Definitions.hex_65.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MolecularApproximation
import Theorems.hex_e2.hex_80.Thm_OAI_LipschitzCounterexample_WeakSequences_weakCauchy_biddual_limit

-- ---- from OAI.Analysis.LipschitzEquivalence.BidualSeparation ----
namespace OAI

universe uE

noncomputable section
namespace LipschitzCounterexample.WeakSequences
open scoped NNReal Topology BigOperators
open Filter Set
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem nonconvergent_biddual_gap [CompleteSpace E] {u : ℕ → E} (hu : WeakCauchy u)
    (hno : ¬ ∃ x : E, ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ∃ (φ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) (d : ℝ), 0 < d ∧
      (∀ f, Tendsto (fun n => f (u n)) atTop (𝓝 (φ f))) ∧
      ∀ x : E, d ≤ ‖φ-NormedSpace.inclusionInDoubleDual ℝ E x‖ := by
  obtain ⟨φ,hφ⟩ := weakCauchy_biddual_limit hu
  let I : E →ₗᵢ[ℝ] ((E →L[ℝ] ℝ) →L[ℝ] ℝ) := NormedSpace.inclusionInDoubleDualLi ℝ
  have hnot : φ ∉ Set.range I := by
    rintro ⟨x,hx⟩
    apply hno
    refine ⟨x,fun f => ?_⟩
    simpa [← hx,I,NormedSpace.inclusionInDoubleDualLi,NormedSpace.inclusionInDoubleDual] using hφ f
  have hI : Isometry (I : E → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) := I.isometry
  have hclosed : IsClosed (Set.range I) := hI.isClosedEmbedding.isClosed_range
  have hnot' : φ ∉ closure (Set.range I) := by rwa [hclosed.closure_eq]
  rw [@Metric.mem_closure_iff ((E →L[ℝ] ℝ) →L[ℝ] ℝ) inferInstance] at hnot'
  push Not at hnot'
  obtain ⟨d,hd,hgap⟩ := hnot'
  refine ⟨φ,d,hd,hφ,fun x => ?_⟩
  have h := hgap (I x) ⟨x,rfl⟩
  rw [show dist φ (I x) = ‖φ-I x‖ from
    @dist_eq_norm ((E →L[ℝ] ℝ) →L[ℝ] ℝ) inferInstance φ (I x)] at h
  exact h

end LipschitzCounterexample.WeakSequences
end

end OAI

-- ---- platform node ----
open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.WeakSequences
open scoped NNReal Topology BigOperators
open Filter Set


theorem solution.{uE} : type_of% @_root_.OAI.LipschitzCounterexample.WeakSequences.nonconvergent_biddual_gap.{uE} := @_root_.OAI.LipschitzCounterexample.WeakSequences.nonconvergent_biddual_gap.{uE}
