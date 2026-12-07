-- Prove2me | solution 1 for GlobalTheory.LeviNormal.conj_mem_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:18.374737+00:00
-- url     : https://prove2.me/submissions/51b700e1-28c9-4585-8778-40d7b8e2101b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalisesUnip
import Theorems.hex_31.hex_8d.Thm_P2M_GlobalTheory_LeviNormal_mat_mul__2d9738bcfc93
import Theorems.hex_b5.hex_24.Thm_P2M_GlobalTheory_LeviNormal_mat_one__f89620031ce3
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviNormal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.LeviNormal
theorem _root_.solution {n n₁ : ℕ} {J : Matrix (Fin n) (Fin n) E} (H : Plane E n n₁) (g : UA σ J) (c d : AE F E)
    (hcd : c * d = 1) (hx : mat g *ᵥ incV F H.x = c • incV F H.x) (hx' : mat g⁻¹ *ᵥ incV F H.x = d • incV F H.x)
    (hι' : mat g⁻¹ * incM F H.ι = incM F H.ι) (u : UA σ J)
    (hu : mat u *ᵥ incV F H.x = incV F H.x ∧
      ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + a • incV F H.x) :
    mat (g * u * g⁻¹) *ᵥ incV F H.x = incV F H.x ∧
      ∀ z, ∃ a : AE F E, mat (g * u * g⁻¹) *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + a • incV F H.x := by
  have hgi : mat g * mat g⁻¹ = 1 := by rw [← mat_mul', mul_inv_cancel, mat_one']
  have hι : mat g * incM F H.ι = incM F H.ι := by
    conv_lhs => rw [← hι']
    rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]
  constructor
  · rw [mat_mul', mat_mul', ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hu.1,
      hx, smul_smul, mul_comm, hcd, one_smul]
  · intro z
    obtain ⟨a, ha⟩ := hu.2 z
    refine ⟨a * c, ?_⟩
    have e1 : mat g⁻¹ *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z := by rw [Matrix.mulVec_mulVec, hι']
    rw [mat_mul', mat_mul', ← Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec, ha,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, hι, Matrix.mulVec_smul, hx, smul_smul]
end GlobalTheory.LeviNormal
