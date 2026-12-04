-- Prove2me | solution 1 for GlobalTheory.PlaneSkewDual.form_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:15.589822+00:00
-- url     : https://prove2.me/submissions/db115a9d-bd17-4ed3-93e6-b2b797dc1f52

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_e4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalComplementHyperbolicPlaneLatticeSelfDu
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaneSkewDual
theorem _root_.solution (σ : E →ₐ[F] E) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E) (ι : Matrix (Fin n) (Fin n₁) E)
    (u u' : Fin n₁ → E) : form σ (ιᵀ * J * ι.map σ) u u' = form σ J (ι *ᵥ u) (ι *ᵥ u') := by
  unfold form
  have h : (fun i => σ ((ι *ᵥ u') i)) = ι.map σ *ᵥ (fun i => σ (u' i)) := by
    funext i
    exact RingHom.map_mulVec (σ : E →+* E) ι u' i
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
end GlobalTheory.PlaneSkewDual
