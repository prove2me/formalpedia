-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:43:39.262071+00:00
-- url     : https://prove2.me/submissions/6075d9e7-bb96-4482-8300-3a0b9171045c

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
import Theorems.hex_13.hex_1c.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_det_ne
import Theorems.hex_8a.hex_5f.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_det_kr
import Theorems.hex_a5.hex_a2.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_modulus_inv_det
import Theorems.hex_ba.hex_ca.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_modulus_tinv_det
import Theorems.hex_67.hex_83.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_mp_neg_two
import Theorems.hex_08.hex_f6.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_dFT_eq
import Theorems.hex_3f.hex_48.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_Rpart_eq
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero
import Theorems.hex_cf.hex_b6.Thm_P2M_GroundTheory_Heights__Theta_integral_comp_mulVec_030673695941


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle),
    IsStd ψ → ∀ (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h z : GL (Fin 2) F),
    dFT ψ Φ (tinv (dg2 (-1) (-1) * z)⁻¹ * w2 * h).val
        (((dg2 (-1) (-1) * z)⁻¹ : GL (Fin 2) F).val *ᵥ e1) =
      mp (GeneralLinearGroup.det z) (-2) * mp (GeneralLinearGroup.det h) (-2) *
        Rpart ψ (Pf Φ h z) := by
  intro F _ _ _ _ _ _ ψ _ Φ h z
  have hP : (kr (z⁻¹ : GL (Fin 2) F).val (tinv h).val).det ≠ 0 := by
    rw [det_kr]
    exact mul_ne_zero (pow_ne_zero _ (det_ne _)) (pow_ne_zero _ (det_ne _))
  have key := GroundTheory.Heights₂.Theta.integral_comp_mulVec (ψ := ψ) hP
    (gI ψ Φ (-(z.valᵀ * w2.val * h.val)) ((z⁻¹ : GL (Fin 2) F).val *ᵥ e1))
  have hm : modulus (kr (z⁻¹ : GL (Fin 2) F).val (tinv h).val).det =
      (modulus (z.val).det)⁻¹ ^ 2 * (modulus (h.val).det)⁻¹ ^ 2 := by
    rw [det_kr, modulus_mul, pow_two, pow_two, modulus_mul, modulus_mul, modulus_inv_det,
      modulus_tinv_det, pow_two, pow_two]
  rw [dFT_eq, Rpart_eq, key, mp_neg_two, mp_neg_two, ← mul_assoc]
  have hc : (((((modulus (z.val).det)⁻¹ ^ 2 : ℝ≥0) : ℝ) : ℂ) *
      ((((modulus (h.val).det)⁻¹ ^ 2 : ℝ≥0) : ℝ) : ℂ)) *
      ((((modulus (kr (z⁻¹ : GL (Fin 2) F).val (tinv h).val).det)⁻¹ : ℝ≥0) : ℝ) : ℂ) = 1 := by
    have h0 : (modulus (z.val).det)⁻¹ ^ 2 * (modulus (h.val).det)⁻¹ ^ 2 ≠ 0 :=
      hm ▸ modulus_ne_zero hP
    have h1 := mul_inv_cancel₀ h0
    rw [hm]
    exact_mod_cast h1
  rw [hc, one_mul]
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
