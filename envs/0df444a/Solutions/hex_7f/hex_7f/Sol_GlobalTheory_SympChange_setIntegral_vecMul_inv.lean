-- Prove2me | solution 1 for GlobalTheory.SympChange.setIntegral_vecMul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:15:17.327272+00:00
-- url     : https://prove2.me/submissions/40ac29d2-aa30-4091-887b-9d4bce93623a

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq
import Theorems.hex_90.hex_56.Thm_GlobalTheory_SympChange_measurePreserving_vecMul
import Theorems.hex_31.hex_a4.Thm_GlobalTheory_SympChange_inv_mul_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.SympChange
namespace GlobalTheory.SympChange
theorem _root_.solution {g : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : Sp g) (D : Set (Fl g)) (φ : Fl g → F) :
    ∫ x in (fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D, φ (x ᵥ* (γ⁻¹).mat) = ∫ x in D, φ x := by
  have hmp := measurePreserving_vecMul γ⁻¹
  let e : Fl g ≃L[ℝ] Fl g :=
    { toLinearEquiv :=
        { Matrix.vecMulLinear (γ⁻¹).mat with
          invFun := fun x => x ᵥ* γ.mat
          left_inv := fun x => by
            simp [Matrix.vecMul_vecMul, inv_mul_mat]
          right_inv := fun x => by
            have h : γ.mat * (γ⁻¹).mat = 1 := by
              have := inv_mul_mat γ⁻¹; simpa using this
            simp [Matrix.vecMul_vecMul, h] }
      continuous_toFun := (Matrix.vecMulLinear (γ⁻¹).mat).continuous_of_finiteDimensional
      continuous_invFun := (Matrix.vecMulLinear γ.mat).continuous_of_finiteDimensional }
  have hemb : MeasurableEmbedding (fun x : Fl g => x ᵥ* (γ⁻¹).mat) :=
    e.toHomeomorph.measurableEmbedding
  exact hmp.setIntegral_preimage_emb hemb φ D
end GlobalTheory.SympChange
