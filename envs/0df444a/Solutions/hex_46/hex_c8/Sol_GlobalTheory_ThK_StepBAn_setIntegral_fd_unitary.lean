-- Prove2me | solution 1 for GlobalTheory.ThK.StepBAn.setIntegral_fd_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T17:25:47.691077+00:00
-- url     : https://prove2.me/submissions/740d7f46-7a4d-4bae-bc62-52ca43ca20ad

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationConstantStatement
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneThetaIntegralStatement
import Definitions.hex_9b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBConstantTermThetaLiftStatement
import Definitions.hex_09.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibility
import Theorems.hex_fe.hex_69.Thm_GlobalTheory_ThK_StepBAn_setIntegral_fd_smul
import Theorems.hex_22.hex_4e.Thm_GlobalTheory_RatUDisc_countable_ratU
import Theorems.hex_27.hex_6b.Thm_GlobalTheory_UnipCT_countable_ratU
import Theorems.hex_30.hex_16.Thm_GlobalTheory_UnipCT_topFacts
import Theorems.hex_7d.hex_97.Thm_GlobalTheory_UnitaryVol_countable_ratU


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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.StepBAn
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.StepBAn
theorem _root_.solution {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (μ μ₀ : Measure (UA σ J)) [μ.IsHaarMeasure]
    [μ₀.IsHaarMeasure] (𝓕 𝓕₀ : Set (UA σ J)) (h𝓕 : IsFundamentalDomain (ratU σ J) 𝓕 μ)
    (h𝓕₀ : IsFundamentalDomain (ratU σ J) 𝓕₀ μ₀) (g : UA σ J → ℂ) (hg : ∀ γ ∈ ratU σ J, ∀ x, g (γ * x) = g x) :
    ∃ c : ℝ, ∫ x in 𝓕, g x ∂μ = c • ∫ x in 𝓕₀, g x ∂μ₀ := by
  obtain ⟨i1, i2, i3, i4⟩ := GlobalTheory.UnipCT.topFacts (F := F) σ J
  haveI : BorelSpace (UA σ J) := ⟨rfl⟩
  haveI := GlobalTheory.UnipCT.countable_ratU (σ := σ) (F := F) J
  exact ⟨_, setIntegral_fd_smul (ratU σ J) g hg μ μ₀ 𝓕 𝓕₀ h𝓕 h𝓕₀⟩
end GlobalTheory.ThK.StepBAn
