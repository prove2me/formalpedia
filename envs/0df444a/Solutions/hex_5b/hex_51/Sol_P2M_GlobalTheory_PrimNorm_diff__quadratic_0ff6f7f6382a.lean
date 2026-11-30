-- Prove2me | solution 1 for P2M_GlobalTheory_PrimNorm_diff__quadratic_0ff6f7f6382a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:48:48.456165+00:00
-- url     : https://prove2.me/submissions/8e7ea456-687a-4319-94a4-e74ea2b1a5b0

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Theorems.hex_f4.hex_07.Thm_P2M_GlobalTheory_PrimNorm_diff__comm_c1cdcfc1c35a
import Theorems.hex_e6.hex_46.Thm_P2M_GlobalTheory_PrimNorm_diff__mul_left_de1fac0ae622
import Theorems.hex_b4.hex_cc.Thm_P2M_GlobalTheory_PrimNorm_diff__mul_right_0ce901a6f90a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNorm
open GlobalTheory.MulPull
variable {A U : Type} [CommGroup A] [CommGroup U]
variable {m : A → U}
variable (hc : ∀ x y z, diff₃ m x y z = 1)
include hc
namespace GlobalTheory.PrimNorm
theorem _root_.solution (w w' : A →* A) (hw : ∀ y, w y * w' y = y)
    (ha : ∀ x y, diff₂ m (w x) y = diff₂ m x (w' y)) (x y : A) :
    diff₂ (fun x => diff₂ m x (w x)) x y = diff₂ m x y := by
  have o : diff₂ m 1 (w 1) = 1 := mul_eq_left.1 ((diff₂_mul_left hc 1 1 _).symm.trans (by rw [_root_.mul_one]))
  have e : diff₂ m x y = diff₂ m x (w y) * diff₂ m y (w x) := by
    rw [diff₂_comm y, ha, ← diff₂_mul_right hc, hw]
  rw [e]
  show diff₂ m (x * y) (w (x * y)) * (diff₂ m x (w x))⁻¹ * (diff₂ m y (w y))⁻¹ * diff₂ m 1 (w 1) = _
  rw [o, map_mul, diff₂_mul_left hc, diff₂_mul_right hc, diff₂_mul_right hc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel
end GlobalTheory.PrimNorm
