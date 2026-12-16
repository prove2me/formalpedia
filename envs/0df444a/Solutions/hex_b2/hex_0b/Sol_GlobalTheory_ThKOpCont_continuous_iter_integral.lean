-- Prove2me | solution 1 for GlobalTheory.ThKOpCont.continuous_iter_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:35:39.837771+00:00
-- url     : https://prove2.me/submissions/44a5b0fa-19b5-4094-a624-caa8c59da875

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
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_4f.hex_f7.Thm_GlobalTheory_TateConv_bound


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
namespace GlobalTheory.ThKOpCont
theorem _root_.solution {Y Kt L : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [TopologicalSpace Kt] [FirstCountableTopology Kt] [MeasurableSpace Kt] [OpensMeasurableSpace Kt]
    [MeasurableSpace L] {μK : Measure Kt} [IsFiniteMeasure μK] {μ : Measure L}
    (f : Kt → L → Y → ℂ)
    (hy : ∀ k l, Continuous (f k l))
    (hk : ∀ l y, Continuous fun k => f k l y)
    (hl : ∀ k y, AEStronglyMeasurable (fun l => f k l y) μ)
    (hdom : ∀ y₀, ∃ U ∈ 𝓝 y₀, ∃ G : L → ℝ, Integrable G μ ∧ ∀ k l, ∀ y ∈ U, ‖f k l y‖ ≤ G l) :
    Continuous fun y => ∫ k, ∫ l, f k l y ∂μ ∂μK := by
  have hin : ∀ k, Continuous fun y => ∫ l, f k l y ∂μ := by
    intro k
    refine continuous_iff_continuousAt.2 fun y₀ => ?_
    obtain ⟨U, hU, G, hG, hb⟩ := hdom y₀
    exact continuousAt_of_dominated (Eventually.of_forall fun y => hl k y)
      (eventually_of_mem hU fun y hy => Eventually.of_forall fun l => hb k l y hy) hG
      (Eventually.of_forall fun l => (hy k l).continuousAt)
  have hink : ∀ y, Continuous fun k => ∫ l, f k l y ∂μ := by
    intro y
    refine continuous_iff_continuousAt.2 fun k₀ => ?_
    obtain ⟨U, hU, G, hG, hb⟩ := hdom y
    exact continuousAt_of_dominated (Eventually.of_forall fun k => hl k y)
      (Eventually.of_forall fun k => Eventually.of_forall fun l => hb k l y (mem_of_mem_nhds hU)) hG
      (Eventually.of_forall fun l => (hk l y).continuousAt)
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨U, hU, G, hG, hb⟩ := hdom y₀
  refine continuousAt_of_dominated (bound := fun _ => ∫ l, G l ∂μ)
    (Eventually.of_forall fun y => (hink y).aestronglyMeasurable) ?_ (integrable_const _)
    (Eventually.of_forall fun k => (hin k).continuousAt)
  refine eventually_of_mem hU fun y hy => Eventually.of_forall fun k => ?_
  exact norm_integral_le_of_norm_le hG (Eventually.of_forall fun l => hb k l y hy)
end GlobalTheory.ThKOpCont
