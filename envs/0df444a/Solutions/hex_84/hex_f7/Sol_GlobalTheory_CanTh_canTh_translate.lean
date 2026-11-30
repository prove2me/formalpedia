-- Prove2me | solution 1 for GlobalTheory.CanTh.canTh_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:17:12.045322+00:00
-- url     : https://prove2.me/submissions/c5765658-ccab-451f-a4ac-0047337be22a

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_90.hex_17.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SetIntegralPowEqZeroOfPosFreqEuclidean
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_99.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemThetaDomainIffIsSiegelAddTranspose
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMulDotProductLeOfIsCompactThetaDomain
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_DifferentiableOnThetaProdOfNormal
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Theorems.hex_e5.hex_ae.Thm_GlobalTheory_CanTh_thetaChar_eq_theta
import Theorems.hex_4a.hex_2a.Thm_GlobalTheory_CanTh_isSymm_imInv
import Theorems.hex_fd.hex_6b.Thm_GlobalTheory_CanTh_dot_imInv_eq_hermForm_add
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_c4.hex_27.Thm_ReciprocityTheory_PTheta_dot_mulVec_symm
import Theorems.hex_0d.hex_57.Thm_ReciprocityTheory_PTheta_thetaRealTransl_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open Complex Matrix Filter Topology ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.CanTh
variable {g : ℕ}
variable {τ : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CanTh
theorem _root_.solution (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef) (a b a' b' : Fin g → ℝ)
    {y : Fin g → ℂ} (hy : y = (fun i => (b' i : ℂ)) + τ *ᵥ fun i => (a' i : ℂ)) (ζ : Fin g → ℂ) :
    cexp (-(π * hermForm (imInv τ) ζ y) - π / 2 * hermForm (imInv τ) y y) * canTh τ a b (ζ + y) =
      translConst b a' b' * canTh τ (a + a') (b + b') ζ := by
  have h1 := dot_imInv_eq_hermForm_add hp a' b' ζ
  have h2 := dot_imInv_eq_hermForm_add hp a' b' y
  rw [← hy] at h1 h2
  have h3 := dot_mulVec_symm (isSymm_imInv hs) ζ y
  have h4 := thetaRealTransl_holds (Fin g) a b a' b' ζ τ hs
  have e : ζ + τ *ᵥ ofRealVec a' + ofRealVec b' = ζ + y := by
    rw [hy, add_assoc, add_comm (τ *ᵥ _)]
    rfl
  have h5 : (y ⬝ᵥ fun i => (a' i : ℂ)) =
      ((a' ⬝ᵥ b' : ℝ) : ℂ) + ofRealVec a' ⬝ᵥ τ *ᵥ ofRealVec a' := by
    rw [hy, add_dotProduct, dotProduct_comm (τ *ᵥ _)]
    congr 1
    simp [dotProduct, mul_comm]
  have h6 : ofRealVec a' ⬝ᵥ (ζ + ofRealVec b + ofRealVec b') =
      (ζ ⬝ᵥ fun i => (a' i : ℂ)) + ((a' ⬝ᵥ b : ℝ) : ℂ) + ((a' ⬝ᵥ b' : ℝ) : ℂ) := by
    simp [dotProduct, ofRealVec, mul_add, Finset.sum_add_distrib, mul_comm]
  rw [e, h6] at h4
  rw [canTh, canTh, thetaChar_eq_theta, thetaChar_eq_theta, h4, translConst, eC]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h3, h1, h2, h5]
  ring
end GlobalTheory.CanTh
