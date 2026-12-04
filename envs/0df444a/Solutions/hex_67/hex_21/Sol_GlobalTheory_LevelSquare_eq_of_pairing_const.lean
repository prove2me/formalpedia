-- Prove2me | solution 1 for GlobalTheory.LevelSquare.eq_of_pairing_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:07:10.16181+00:00
-- url     : https://prove2.me/submissions/9247a819-b561-4a59-a01e-3d46b2a83d83

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelEqOfPowEqOfHasTh
import Theorems.hex_22.hex_3c.Thm_GlobalTheory_LevelSquare_biadd_eq_zero
import Theorems.hex_df.hex_58.Thm_GlobalTheory_LevelSquare_div_prod_pow_eq_one
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.LevelSquare
namespace GlobalTheory.LevelSquare
theorem _root_.solution {H U I : Type} [CommGroup H] [CommGroup U] [Fintype I] {n r k : ℕ} (hn : Odd n)
    (e : H →* H →* U) (skew : ∀ x y, e y x = (e x y)⁻¹) (hH : ∀ x : H, x ^ n ^ r = 1)
    (iso : ∀ x y, x ^ k = 1 → y ^ k = 1 → e x y = 1) (nd : ∀ x, (∀ y, e x y = 1) → x = 1) (y z : I → H)
    (hyz : ∀ i j, e (y i) (y j) = e (z i) (z j)) (hk : ∀ i, y i ^ k = z i ^ k)
    (span : ∀ x, ∃ a : I → ℤ, x = ∏ i, y i ^ a i) (T : Set (I → ℤ)) (hT : ∀ x, ∃ t ∈ T, ∃ a, x = t + n • a) (c : U)
    (hc : ∀ t ∈ T, e (∏ i, z i ^ t i) ((∏ i, y i ^ t i) / ∏ i, z i ^ t i) = c) : y = z := by
  let Y : (I → ℤ) → H := fun a => ∏ i, y i ^ a i
  let Z : (I → ℤ) → H := fun a => ∏ i, z i ^ a i
  have hD : ∀ a, (Y a / Z a) ^ k = 1 := div_prod_pow_eq_one hk
  have hYZ : ∀ a b, e (Y a) (Y b) = e (Z a) (Z b) := fun a b => by
    simp only [Y, Z, map_prod, map_zpow, MonoidHom.finsetProd_apply, MonoidHom.zpow_apply, hyz]
  have hY : ∀ a b, e (Y a) (Y b / Z b) = e (Z a) (Y b / Z b) := fun a b => by
    rw [← div_eq_one, ← MonoidHom.div_apply, ← map_div]
    exact iso _ _ (hD a) (hD b)
  let B : (I → ℤ) →+ (I → ℤ) →+ Additive U := AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
    (fun b => Additive.ofMul (e (Z a) (Y b / Z b))) fun b b' => by
      simp only [Y, Z, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, mul_div_mul_comm, map_mul, ofMul_mul])
    fun a a' => AddMonoidHom.ext fun b => by
      simp only [Z, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, map_mul, MonoidHom.mul_apply, ofMul_mul,
        AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
  have hB := biadd_eq_zero (r := r) hn B (fun a b => by
      refine congrArg Additive.ofMul (show e (Z a) (Y b / Z b) = e (Z b) (Y a / Z a) from ?_)
      rw [← hY b a, map_div, map_div, hYZ, skew (Z a) (Y b), skew (Z a) (Z b), inv_div_inv])
    (fun a b => by
      show Additive.ofMul (e (Z a) (Y b / Z b) ^ n ^ r) = 0
      rw [← map_pow, hH, map_one, ofMul_one]) T hT (Additive.ofMul c) fun t ht => congrArg Additive.ofMul (hc t ht)
  classical
  funext i
  refine div_eq_one.1 (nd _ fun x => ?_)
  obtain ⟨a, rfl⟩ := span x
  have h := (hY a (Pi.single i 1)).trans (congrArg Additive.toMul (hB a (Pi.single i 1)))
  have s : ∀ w : I → H, ∏ j, w j ^ (Pi.single i 1 : I → ℤ) j = w i := fun w => by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp)]
    simp
  simp only [Y, Z, s] at h
  rw [skew, h]
  exact inv_one
end GlobalTheory.LevelSquare
