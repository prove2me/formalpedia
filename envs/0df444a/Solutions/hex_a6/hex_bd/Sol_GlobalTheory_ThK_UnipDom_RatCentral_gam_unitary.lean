-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatCentral.gam_unitary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:13:34.771253+00:00
-- url     : https://prove2.me/submissions/bc814623-5bee-4120-9874-e3780670a30b

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Theorems.hex_d2.hex_f8.Thm_GlobalTheory_ThK_UnipDom_RatCentral_vecMul_vc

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : ∀ i j, σ (J j i) = -J i j) {x : Fin n → E} (hxx : form σ J x x = 0) (q : F) :
    (gam σ J x (algebraMap F E q))ᵀ * J * (gam σ J x (algebraMap F E q)).map σ = J := by
  have hm : (gam σ J x (algebraMap F E q)).map σ =
      1 - algebraMap F E q • Matrix.vecMulVec (fun i => σ (x i)) (fun j => σ (vc σ J x j)) := by
    ext i j
    simp [gam, Matrix.one_apply, Matrix.vecMulVec_apply, apply_ite σ, AlgHom.map_smul_of_tower, map_mul]
  have e1 : J * Matrix.vecMulVec (fun i => σ (x i)) (fun j => σ (vc σ J x j)) =
      Matrix.vecMulVec (vc σ J x) (fun j => σ (vc σ J x j)) := by rw [Matrix.mul_vecMulVec]; rfl
  have e2 : Matrix.vecMulVec (vc σ J x) x * J = -Matrix.vecMulVec (vc σ J x) (fun j => σ (vc σ J x j)) := by
    rw [Matrix.vecMulVec_mul, vecMul_vc hσ hJ, Matrix.vecMulVec_neg]
  have e3 : x ᵥ* J ⬝ᵥ (fun i => σ (x i)) = 0 := by rw [← Matrix.dotProduct_mulVec]; exact hxx
  rw [hm]
  simp only [gam, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
    sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, e1, e2, Matrix.mul_assoc]
  have e4 : Matrix.vecMulVec (vc σ J x) (fun j => σ (vc σ J x j)) * Matrix.vecMulVec (fun i => σ (x i)) (fun j => σ (vc σ J x j)) = 0 := by
    have : (fun j => σ (vc σ J x j)) = -(x ᵥ* J) := by rw [vecMul_vc hσ hJ, neg_neg]
    rw [Matrix.vecMulVec_mul_vecMulVec, this, neg_dotProduct, e3, neg_zero, zero_smul, Matrix.vecMulVec_zero]
  rw [Matrix.neg_mul, e4]
  simp
