-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.CoSkew.fA_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:40:56.194201+00:00
-- url     : https://prove2.me/submissions/f160cb69-1903-4049-a643-0de69b589bf7

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_ThK_UnipDom_MatEq_fA_smul_right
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.CoSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
theorem _root_.solution (a : AE F E) (v w : Fin n → AE F E) : fA σ J v (a • w) = cA σ a * fA σ J v w := by
  first
  | exact (GlobalTheory.ThK.UnipDom.MatEq.fA_smul_right σ J a v w)
  | (intros; exact (GlobalTheory.ThK.UnipDom.MatEq.fA_smul_right σ J a v w))
  | (apply GlobalTheory.ThK.UnipDom.MatEq.fA_smul_right <;> first | assumption | infer_instance)
