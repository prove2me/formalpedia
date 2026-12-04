-- Prove2me | solution 1 for GroundTheory.Global.exists_invConst_reduceIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:00:21.945433+00:00
-- url     : https://prove2.me/submissions/cdae2029-d3ba-425c-9af6-f64267d3fdda

import Mathlib
import Definitions.hex_ad.hex_cb.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDegree
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_44.hex_35.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDifferential
import Theorems.hex_00.hex_3f.Thm_GroundTheory_Global_isogCoeff_mul
import Theorems.hex_3b.hex_28.Thm_GroundTheory_Global_algebraMap_gauss_const
import Theorems.hex_f2.hex_1c.Thm_GroundTheory_Global_algebraMap_gaussDeriv
import Theorems.hex_69.hex_9b.Thm_GroundTheory_Global_gaussResidue_gaussDeriv
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_80.hex_f5.Thm_GroundTheory_Global_algebraMap_invConst
import Theorems.hex_80.hex_0a.Thm_GroundTheory_Global_exists_isogeny_coords
import Theorems.hex_52.hex_93.Thm_GroundTheory_Global_gaussResidue_residue_algebraMap
import Theorems.hex_ee.hex_57.Thm_GroundTheory_Global_reduceFF_some
import Theorems.hex_a5.hex_04.Thm_GroundTheory_Global_reduceIsogeny_val
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped Polynomial.Bivariate
universe u
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W W' : WeierstrassCurve 𝒪)
  [W.IsElliptic] [W'.IsElliptic] (φ : Isogeny (W.baseChange K) (W'.baseChange K))
set_option maxHeartbeats 1000000
namespace GroundTheory.Global
theorem _root_.solution :
    ∃ c : 𝒪, algebraMap 𝒪 K c = invConst φ ∧
      residue 𝒪 c = invConst (reduceIsogeny K W W' φ) := by
  obtain ⟨x, y, h, hφ⟩ := exists_isogeny_coords K W W' φ
  obtain ⟨h', hred⟩ := reduceFF_some K W W' h
  have hφ' : (reduceIsogeny K W W' φ).1 = Point.some _ _ h' := by
    rw [reduceIsogeny_val, hφ, hred]
  set u : gaussRing W := 2 * y + algebraMap 𝒪 _ W'.a₁ * x + algebraMap 𝒪 _ W'.a₃ with hu_def

  have hu_res : gaussResidue W (residue _ u) = 2 * gaussResidue W (residue _ y) +
      algebraMap (ResidueField 𝒪) _ (W'.map (residue 𝒪)).a₁ * gaussResidue W (residue _ x) +
        algebraMap (ResidueField 𝒪) _ (W'.map (residue 𝒪)).a₃ := by
    simp only [hu_def, map_add, map_mul, map_ofNat, gaussResidue_residue_algebraMap]
    rfl
  have hu_ne : gaussResidue W (residue _ u) ≠ 0 := by
    have hg := (reduceIsogeny K W W' φ).isGenPt
    rw [hφ'] at hg
    have hd := genDen_ne_zero (W'.map (residue 𝒪))
    intro h0
    apply hd
    apply (genEval (W'.map (residue 𝒪)) _ hg).toRingHom.injective
    rw [map_zero, ← h0, hu_res]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_ofNat,
      AlgHom.commutes, genEval_genX, genEval_genY]
    rfl
  have hu : IsUnit u := by
    by_contra hnu
    exact hu_ne (by rw [(residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hnu), map_zero])

  have e1 : isogCoeff φ * algebraMap (gaussRing W) (W.baseChange K).toAffine.FunctionField u =
      algebraMap (gaussRing W) _ (gaussDeriv K W x) := by
    rw [algebraMap_gaussDeriv, ← isogCoeff_mul φ hφ]
    congr 1
    simp only [hu_def, map_add, map_mul, map_ofNat, algebraMap_gauss_const]
    rfl
  set v : gaussRing W := gaussDeriv K W x * ↑hu.unit⁻¹ with hv_def
  have hv : algebraMap (gaussRing W) (W.baseChange K).toAffine.FunctionField v = isogCoeff φ := by
    have hne : algebraMap (gaussRing W) (W.baseChange K).toAffine.FunctionField u ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hu.ne_zero
    rw [hv_def, map_mul, ← e1, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]

  have hint : invConst φ ∈ Set.range (algebraMap 𝒪 K) := by
    by_contra hX
    obtain ⟨t, ht, hte⟩ := exists_inv_mem_of_notMem_range K hX
    have hc0 : invConst φ ≠ 0 := fun h0 => hX ⟨0, by rw [map_zero, h0]⟩
    have h1 : v * algebraMap 𝒪 (gaussRing W) t = 1 := by
      apply IsFractionRing.injective (gaussRing W) (W.baseChange K).toAffine.FunctionField
      rw [map_mul, hv, algebraMap_gauss_const, hte, ← algebraMap_invConst, map_inv₀,
        mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hc0), map_one]
    have : IsUnit (algebraMap 𝒪 (gaussRing W) t) :=
      isUnit_iff_exists_inv.2 ⟨v, by rw [mul_comm]; exact h1⟩
    exact (mem_maximalIdeal _).1 ht ((isUnit_map_iff (algebraMap 𝒪 (gaussRing W)) t).1 this)
  obtain ⟨c, hc⟩ := hint
  refine ⟨c, hc, ?_⟩
  have hvc : algebraMap 𝒪 (gaussRing W) c = v := by
    apply IsFractionRing.injective (gaussRing W) (W.baseChange K).toAffine.FunctionField
    rw [algebraMap_gauss_const, hc, algebraMap_invConst, hv]

  have e2 := isogCoeff_mul (reduceIsogeny K W W' φ) hφ'
  rw [← gaussResidue_gaussDeriv K W x] at e2
  have e2' : isogCoeff (reduceIsogeny K W W' φ) = gaussResidue W (residue _ v) := by
    have hres_u : gaussResidue W (residue _ u) * gaussResidue W (residue _ ↑hu.unit⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, IsUnit.mul_val_inv, map_one, map_one]
    rw [hv_def, map_mul, map_mul, ← e2, ← hu_res, mul_assoc, hres_u, mul_one]
  apply (algebraMap (ResidueField 𝒪) (W.map (residue 𝒪)).toAffine.FunctionField).injective
  rw [algebraMap_invConst, e2', ← hvc, gaussResidue_residue_algebraMap]
end GroundTheory.Global
