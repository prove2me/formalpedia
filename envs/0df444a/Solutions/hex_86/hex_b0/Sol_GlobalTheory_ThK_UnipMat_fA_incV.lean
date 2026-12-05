-- Prove2me | solution 1 for GlobalTheory.ThK.UnipMat.fA_incV
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:50:41.140667+00:00
-- url     : https://prove2.me/submissions/aba3566b-8b86-476f-bccf-c551af87f79f

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinates
import Theorems.hex_83.hex_76.Thm_GlobalTheory_ThK_UnipMat_cA_inclR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v w : Fin n → E) :
    fA σ J (incV F v) (incV F w) = inclR (F := F) (AF F) (form σ J v w) := by
  simp [fA, form, incV, incM, dotProduct, Matrix.mulVec, map_sum, map_mul, cA_inclR]
