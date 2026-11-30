-- Prove2me | solution 1 for GlobalTheory.ObjRigid.exists_eq_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:35:26.204692+00:00
-- url     : https://prove2.me/submissions/68f11aa0-50bc-4506-afcc-9bb01824f584

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory.ObjRigid
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ObjRigid
theorem _root_.solution (D : Datum H) (n : ℕ) (v : D.La) (h : ∀ b, (n : ℤ) ∣ D.EF v b) : ∃ z, v = n • z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, D.unimod.1 (LinearMap.ext fun b => ?_)⟩
    simpa using h b
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let f : D.La →+ ℤ := AddMonoidHom.mk' (fun b => D.EF v b / n) fun b b' => by
    rw [map_add, Int.add_ediv_of_dvd_left (h b)]
  obtain ⟨z, hz⟩ := D.unimod.2 f.toIntLinearMap
  refine ⟨z, D.unimod.1 (LinearMap.ext fun b => ?_)⟩
  rw [map_nsmul, LinearMap.smul_apply, hz]
  exact (Int.mul_ediv_cancel' (h b)).symm
end GlobalTheory.ObjRigid
