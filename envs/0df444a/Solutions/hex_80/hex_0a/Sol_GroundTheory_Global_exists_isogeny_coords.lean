-- Prove2me | solution 1 for GroundTheory.Global.exists_isogeny_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:10:29.792988+00:00
-- url     : https://prove2.me/submissions/0047a07d-0344-429d-8597-9ac8846aea10

import Mathlib
import Definitions.hex_bb.hex_00.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogenyMap
import Definitions.hex_ad.hex_cb.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDegree
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_fb.hex_03.Thm_GroundTheory_Global_pointCongr_eq_zero_iff
import Theorems.hex_cf.hex_cf.Thm_GroundTheory_Global_pointCongr_pointCongr
import Theorems.hex_d3.hex_be.Thm_GroundTheory_Global_pointMapRing_eq_zero_iff
import Theorems.hex_77.hex_49.Thm_GroundTheory_Global_reductionHom_apply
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
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian IntermediateField
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W W' : WeierstrassCurve 𝒪)
variable [W.IsElliptic] [W'.IsElliptic] (φ : Isogeny (W.baseChange K) (W'.baseChange K))
namespace GroundTheory.Global
theorem _root_.solution : ∃ (x y : gaussRing W)
    (h : ((W'.baseChange K).baseChange (W.baseChange K).toAffine.FunctionField).toAffine.Nonsingular
      (algebraMap _ _ x) (algebraMap _ _ y)), φ.1 = Point.some _ _ h := by
  letI : DecidableEq (ResidueField (gaussRing W)) := Classical.decEq _
  have hne : reducePoint (W.baseChange K).toAffine.FunctionField (gaussCurve W W')
      (pointCongr (gaussCurve_map_functionField K W W').symm φ.1) ≠ 0 := by
    intro h0
    apply reduceFF_isogeny_ne_zero K W W' φ
    simp only [reduceFF, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, reductionHom_apply]
    rw [pointCongr_eq_zero_iff, pointMapRing_eq_zero_iff]
    exact h0
  obtain ⟨x, y, h, e⟩ := exists_integral_of_reducePoint_ne_zero _ _ hne
  have e' : φ.1 = pointCongr (gaussCurve_map_functionField K W W') (Point.some _ _ h) := by
    rw [← e, pointCongr_pointCongr]; rfl
  rw [pointCongr_some] at e'
  exact ⟨x, y, _, e'⟩
end GroundTheory.Global
