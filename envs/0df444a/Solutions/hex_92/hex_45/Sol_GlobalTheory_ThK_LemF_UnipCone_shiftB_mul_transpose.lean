-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.UnipCone.shiftB_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T12:03:03.244949+00:00
-- url     : https://prove2.me/submissions/dc6818d8-42cc-4350-a199-58a769625346

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibleStatement
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilTranslationActionStatement
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTorusEvaluationStatement
import Definitions.hex_ea.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorUnitaryCompatibleStatement
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
import Definitions.hex_1a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIntegral
import Theorems.hex_46.hex_5e.Thm_GlobalTheory_DblCompare_vecMulVec_mul_transpose
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_f2.hex_5d.Thm_GlobalTheory_MixXDblInt_vecMulVec_mul_transpose
import Theorems.hex_30.hex_a2.Thm_GlobalTheory_ThK_EvLawA_vecMulVec_mul_transpose
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.UnipCone
namespace GlobalTheory.ThK.LemF.UnipCone
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n n₁ d d₁ : ℕ} (H : Plane E n n₁) (H' : Plane E d d₁) (l : (AE F E)ˣ)
    (M : Matrix (Fin d) (Fin d) (AE F E)) (hM : M *ᵥ incV F H'.x = incV F H'.x) :
    shiftB σ H H' l * Mᵀ = shiftB σ H H' l := by
  rw [shiftB, Matrix.smul_mul, GlobalTheory.ThK.EvLawA.vecMulVec_mul_transpose, hM]
end GlobalTheory.ThK.LemF.UnipCone
