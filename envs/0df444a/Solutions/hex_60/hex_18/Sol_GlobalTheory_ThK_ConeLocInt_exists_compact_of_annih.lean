-- Prove2me | solution 1 for GlobalTheory.ThK.ConeLocInt.exists_compact_of_annih
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:56:24.779364+00:00
-- url     : https://prove2.me/submissions/1b17e0f9-4622-470c-828c-ba60aac79415

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_d0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingModelsCompatibleEval
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompactStatement
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationLocal
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_96.hex_09.Thm_GlobalTheory_AdelicUnitaryTop_properSpace_adicCompletion
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeLocInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.ConeLocInt
theorem _root_.solution (v : Pl F) (χ : AddChar (Fv F v) ℂ) (hχ : χ ≠ 1) {V : Set (Fv F v)} (hV : V ∈ 𝓝 0) :
    ∃ U : Set (Fv F v), IsCompact U ∧ ∀ t, (∀ a ∈ V, χ (a * t) = 1) → t ∈ U := by
  haveI : ProperSpace (Fv F v) := GlobalTheory.AdelicUnitaryTop.properSpace_adicCompletion F v
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hχ
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨Metric.closedBall 0 (‖x‖ / ε), isCompact_closedBall _ _, fun t ht => ?_⟩
  by_contra h
  rw [mem_closedBall_zero_iff, not_le] at h
  have hp : 0 < ‖t‖ := lt_of_le_of_lt (by positivity) h
  have ht0 : t ≠ 0 := norm_pos_iff.1 hp
  refine hx ?_
  have := ht (x / t) (hb (by
    rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ hε).1 h))
  rwa [div_mul_cancel₀ _ ht0] at this
end GlobalTheory.ThK.ConeLocInt
