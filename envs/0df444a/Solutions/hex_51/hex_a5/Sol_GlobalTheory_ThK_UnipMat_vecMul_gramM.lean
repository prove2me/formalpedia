-- Prove2me | solution 1 for GlobalTheory.ThK.UnipMat.vecMul_gramM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:20:54.572491+00:00
-- url     : https://prove2.me/submissions/ed6429da-e5b3-41c2-9e68-5ef8cd84e1fe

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
variable (σ : E →ₐ[F] E)
theorem solution {d₁ : ℕ} (J : Matrix (Fin (d₁ + 2)) (Fin (d₁ + 2)) E) (H' : Plane E (d₁ + 2) d₁)
    (v : Fin (d₁ + 2) → AE F E) : v ᵥ* incM F (gramM σ J H') = fun k => fA σ J v (incV F (colE H' k)) := by
  funext k
  simp [Matrix.vecMul, dotProduct, fA, Matrix.mulVec, incM, incV, gramM, basM, Matrix.mul_apply, map_sum, map_mul,
    cA_inclR, Finset.mul_sum]
