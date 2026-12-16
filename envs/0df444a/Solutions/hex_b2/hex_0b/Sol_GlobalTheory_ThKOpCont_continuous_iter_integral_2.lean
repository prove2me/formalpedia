-- Prove2me | solution 2 for GlobalTheory.ThKOpCont.continuous_iter_integral
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:39:58.834278+00:00
-- url     : https://prove2.me/submissions/f36153ab-1d37-47e0-9aef-8615e79dc4b9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseAStatement
import Definitions.hex_d5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseASecondStatement
import Definitions.hex_a5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseAThirdStatement
import Definitions.hex_55.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseAFourthStatement
import Definitions.hex_3d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKOpCont
theorem _root_.solution {Y Kt L : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [TopologicalSpace Kt] [FirstCountableTopology Kt] [MeasurableSpace Kt] [OpensMeasurableSpace Kt]
    [MeasurableSpace L] {μK : Measure Kt} [IsFiniteMeasure μK] {μ : Measure L}
    (f : Kt → L → Y → ℂ)
    (hy : ∀ k l, Continuous (f k l))
    (hk : ∀ l y, Continuous fun k => f k l y)
    (hl : ∀ k y, AEStronglyMeasurable (fun l => f k l y) μ)
    (hdom : ∀ y₀, ∃ U ∈ 𝓝 y₀, ∃ G : L → ℝ, Integrable G μ ∧ ∀ k l, ∀ y ∈ U, ‖f k l y‖ ≤ G l) :
    Continuous fun y => ∫ k, ∫ l, f k l y ∂μ ∂μK := by
  have inner_cont_k : ∀ y, Continuous fun k => ∫ l, f k l y ∂μ := by
    intro y
    obtain ⟨U, hU, G, hG, hb⟩ := hdom y
    refine continuous_iff_continuousAt.2 fun k₀ => continuousAt_of_dominated (bound := G) ?_ ?_ hG ?_
    · exact Filter.Eventually.of_forall fun k => hl k y
    · exact Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun l => hb k l y (mem_of_mem_nhds hU)
    · exact Filter.Eventually.of_forall fun l => (hk l y).continuousAt
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨U, hU, G, hG, hb⟩ := hdom y₀
  refine continuousAt_of_dominated (bound := fun _ => ∫ l, G l ∂μ) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun y => (inner_cont_k y).aestronglyMeasurable
  · filter_upwards [hU] with y hy
    exact Filter.Eventually.of_forall fun k =>
      norm_integral_le_of_norm_le hG (Filter.Eventually.of_forall fun l => hb k l y hy)
  · refine Filter.Eventually.of_forall fun k => ?_
    refine continuousAt_of_dominated (bound := G) ?_ ?_ hG ?_
    · exact Filter.Eventually.of_forall fun y => hl k y
    · filter_upwards [hU] with y hy
      exact Filter.Eventually.of_forall fun l => hb k l y hy
    · exact Filter.Eventually.of_forall fun l => (hy k l).continuousAt
