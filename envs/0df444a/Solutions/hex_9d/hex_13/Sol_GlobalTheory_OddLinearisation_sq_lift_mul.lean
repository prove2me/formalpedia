-- Prove2me | solution 1 for GlobalTheory.OddLinearisation.sq_lift_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:23.912526+00:00
-- url     : https://prove2.me/submissions/234470a9-a9c3-410c-851a-67de04a2bbe7

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Definitions.hex_30.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibresStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymAndLinearisationOdd
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.OddLinearisation
open KerPow ThetaSplit
namespace GlobalTheory.OddLinearisation
theorem _root_.solution {G U : Type} [CommGroup G] [CommGroup U] (f f' F n : G → U) (D D' : G) (a c c' : U)
    (hF : ∀ g, F g = f g * f' (D * g) * a)
    (hc : ∀ g, f g * (f (D * g)⁻¹ * n (D * g) * (n g)⁻¹) = c)
    (hc' : ∀ g, f' g * (f' (D' * g)⁻¹ * n (D' * g) * (n g)⁻¹) = c')
    (comm : ∀ g, f g * f' (D * g) = f' g * f (D' * g)) (g : G) :
    F g * (F (D * D' * (D * D' * g))⁻¹ * n (D * D' * (D * D' * g)) * (n (D * D' * g))⁻¹)⁻¹ =
      f g * (f (D * (D * g))⁻¹ * n (D * (D * g)) * (n (D * g))⁻¹)⁻¹ *
      (f' (D * D * g) * (f' (D' * (D' * (D * D * g)))⁻¹ * n (D' * (D' * (D * D * g))) *
        (n (D' * (D * D * g)))⁻¹)⁻¹) := by
  have e₁ := hF g
  have e₂ := hF (D * D' * (D * D' * g))⁻¹
  have e₃ := hc (D' * (D * D' * g))
  have e₄ := hc' (D * D' * g)
  have e₅ := hc (D * g)
  have e₆ := hc' (D' * (D * D * g))
  have e₇ := comm (D * D' * g)
  have e₈ := comm (D * g)
  rw [show D * (D * D' * (D * D' * g))⁻¹ = (D' * (D * D' * g))⁻¹ by
    rw [_root_.mul_assoc D D' (D * D' * g), mul_inv D, mul_inv_cancel_left]] at e₂
  rw [← _root_.mul_assoc D D'] at e₃
  rw [show D * (D * D' * g) = D' * (D * D * g) by ac_rfl] at e₇
  rw [show D' * (D * g) = D * D' * g by ac_rfl] at e₈
  rw [show f' (D * D * g) = f' (D * (D * g)) by rw [_root_.mul_assoc]]
  apply Additive.ofMul.injective
  replace e₁ := congrArg Additive.ofMul e₁
  replace e₂ := congrArg Additive.ofMul e₂
  replace e₃ := congrArg Additive.ofMul e₃
  replace e₄ := congrArg Additive.ofMul e₄
  replace e₅ := congrArg Additive.ofMul e₅
  replace e₆ := congrArg Additive.ofMul e₆
  replace e₇ := congrArg Additive.ofMul e₇
  replace e₈ := congrArg Additive.ofMul e₈
  simp only [ofMul_mul, ofMul_inv] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ ⊢
  linear_combination (norm := abel) e₁ - e₂ - e₃ - e₄ + e₅ + e₆ - e₇ - e₈
end GlobalTheory.OddLinearisation
