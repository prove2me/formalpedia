-- Prove2me | solution 1 for GlobalTheory.ThKFirstV.haar_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:00:29.766246+00:00
-- url     : https://prove2.me/submissions/1a7aa318-b29c-495f-be45-57724f4f8864

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_80.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBExistsNonzeroConstant
import Theorems.hex_ff.hex_56.Thm_GlobalTheory_ThKFirstV_top_UA
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2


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
open GlobalTheory GlobalTheory.ThKFirstV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThKFirstV
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (μ μ₁ : Measure (UA σ J)) [μ.IsHaarMeasure]
    [μ₁.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ μ = (c : ENNReal) • μ₁ := by
  obtain ⟨h1, h2, h3⟩ := top_UA σ J
  haveI := h1; haveI := h2; haveI := h3
  haveI : BorelSpace (UA σ J) := ⟨rfl⟩
  exact ⟨_, (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₁).ne', Measure.isMulLeftInvariant_eq_smul μ μ₁⟩
end GlobalTheory.ThKFirstV
