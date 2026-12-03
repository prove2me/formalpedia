-- Prove2me | solution 1 for GlobalTheory.TorusQuotientLift.Graded.isLocalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:28:43.321299+00:00
-- url     : https://prove2.me/submissions/52ce1ce1-77e5-475f-bad5-dd0dfda10b86

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfIsAffinePullbackQuotientOfIsNilpotent
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_af.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfRingMaps
import Definitions.hex_64.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KerAppEqMapAppLEOfIsPullback
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusQuotientSchemeOverNilpotentThickening
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_87.hex_d1.Thm_GlobalTheory_AffineThickening_exists_eq_pow_mul
import Theorems.hex_ad.hex_de.Thm_GlobalTheory_AffineThickening_exists_pow_mul_eq_zero
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory.UU GlobalTheory.AffineThickening
noncomputable section
open GlobalTheory GlobalTheory.TorusQuotientLift
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S S' : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G']
variable {i : splitTorus S X ⟶ G} {i' : splitTorus S' X ⟶ G'} {V : G.left.Opens} {V' : G'.left.Opens}
namespace GlobalTheory.TorusQuotientLift
namespace Graded
theorem _root_.solution (hV : IsAffineOpen V) (h : Graded i V) (a : wtZero i V) (W : G.left.Opens) (hle : W ≤ V)
    (e : W = G.left.basicOpen a.1) (h' : Graded i W) :
    letI := ((rs hle).restrict (wtZero i V) (wtZero i W) fun _ hx => IsWt.res hx hle).toAlgebra
    IsLocalization.Away a (wtZero i W) := by
  letI := ((rs hle).restrict (wtZero i V) (wtZero i W) fun _ hx => IsWt.res hx hle).toAlgebra
  refine IsLocalization.Away.mk a ?_ (fun z => ?_) fun x y hxy => ?_
  · have hu : IsUnit (rs hle a.1) := by
      subst e
      exact RingedSpace.isUnit_res_basicOpen G.left.toRingedSpace a.1
    obtain ⟨u, hu⟩ := hu
    have h1 : IsWt i W u.val 0 := hu ▸ IsWt.res a.2 hle
    have h2 : IsWt i W (u⁻¹).val 0 := by simpa using h1.inv
    exact IsUnit.of_mul_eq_one (⟨_, h2⟩ : wtZero i W) (Subtype.ext (by
      change rs hle a.1 * (u⁻¹).val = 1
      rw [← hu, Units.mul_inv]))
  · obtain ⟨n, y, hy⟩ := exists_eq_pow_mul hV hle a.1 z.1 e
    obtain ⟨x, hx, hx'⟩ := h.exists_lift h' (rs hle) (fun _ _ hx => hx.res hle) y (χ := 0)
      (hy ▸ mul_mem (pow_mem (show rs hle a.1 ∈ wtZero i W from IsWt.res a.2 hle) n) z.2)
    refine ⟨n, ⟨x, hx⟩, Subtype.ext ?_⟩
    change z.1 * rs hle a.1 ^ n = rs hle x
    rw [hx', hy, mul_comm]
  · obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero hV hle a.1 (x.1 - y.1) e (by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy)
    rw [mul_sub, sub_eq_zero] at hn
    exact ⟨n, Subtype.ext hn⟩
end Graded
end GlobalTheory.TorusQuotientLift
