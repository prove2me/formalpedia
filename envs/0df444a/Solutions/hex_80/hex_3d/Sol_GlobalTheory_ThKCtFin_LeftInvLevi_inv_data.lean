-- Prove2me | solution 1 for GlobalTheory.ThKCtFin.LeftInvLevi.inv_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:27:43.438931+00:00
-- url     : https://prove2.me/submissions/939fb5f3-c824-497c-84fc-2df74397cc48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_bc.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralStatement
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_dc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAutomorphicFunctionTwist
import Theorems.hex_a4.hex_b6.Thm_P2M_GlobalTheory_ThKCtFin_LeftInvLevi_mat_inv_mul__fd529047dcd7
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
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
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
noncomputable section
open GlobalTheory GlobalTheory.ThKCtFin GlobalTheory.ThKCtFin.LeftInvLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
namespace GlobalTheory.ThKCtFin.LeftInvLevi
theorem _root_.solution {k : UA σ W.J} {a : (AE F E)ˣ} (hx : mat k *ᵥ incV F H'.x = a.1 • incV F H'.x)
    (hι : ∀ z, mat k *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z) :
    mat k⁻¹ *ᵥ incV F H'.x = (a⁻¹).1 • incV F H'.x ∧ ∀ z, mat k⁻¹ *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z := by
  refine ⟨?_, fun z => ?_⟩
  · calc mat k⁻¹ *ᵥ incV F H'.x = ((a⁻¹).1 * a.1) • (mat k⁻¹ *ᵥ incV F H'.x) := by rw [Units.inv_mul, one_smul]
      _ = (a⁻¹).1 • (mat k⁻¹ *ᵥ (a.1 • incV F H'.x)) := by rw [mul_smul, Matrix.mulVec_smul]
      _ = (a⁻¹).1 • incV F H'.x := by rw [← hx, Matrix.mulVec_mulVec, mat_inv_mul', Matrix.one_mulVec]
  · calc mat k⁻¹ *ᵥ (incM F H'.ι *ᵥ z) = mat k⁻¹ *ᵥ (mat k *ᵥ (incM F H'.ι *ᵥ z)) := by rw [hι]
      _ = incM F H'.ι *ᵥ z := by rw [Matrix.mulVec_mulVec, mat_inv_mul', Matrix.one_mulVec]
end GlobalTheory.ThKCtFin.LeftInvLevi
