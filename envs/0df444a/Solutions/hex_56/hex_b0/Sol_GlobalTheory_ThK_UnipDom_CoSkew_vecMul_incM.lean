-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.CoSkew.vecMul_incM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:22:19.100273+00:00
-- url     : https://prove2.me/submissions/1abc91d4-42ee-4086-9e22-c830f1521b1d

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
import Theorems.hex_e4.hex_c3.Thm_GlobalTheory_ThK_UnipDom_CoSkew_cA_inclR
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
theorem solution (w : Fin n → AE F E) (i : Fin n) :
    (w ᵥ* incM F J) i = fA σ J w (incV F (Pi.single i 1)) := by
  have h : (fun k => cA σ (incV F (Pi.single i (1 : E)) k)) = Pi.single i 1 := by
    funext k
    by_cases h : k = i
    · subst h; simp [incV, cA_inclR]
    · simp [incV, h]
  unfold fA
  rw [h, Matrix.mulVec_single_one]
  simp [Matrix.vecMul, dotProduct, Matrix.col]
