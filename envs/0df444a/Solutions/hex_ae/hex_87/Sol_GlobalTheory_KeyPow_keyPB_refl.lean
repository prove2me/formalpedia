-- Prove2me | solution 1 for GlobalTheory.KeyPow.keyPB_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:03:49.040452+00:00
-- url     : https://prove2.me/submissions/5fe404da-85b1-4b38-a5dd-99a69a30f7eb

import Mathlib
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_bd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NilpotentCoordinates
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_91.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gw_isoPullId
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen
import Theorems.hex_6e.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_maps
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_78.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isoPullId_maps
import Theorems.hex_b1.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isoPullId_pgen
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open GlobalTheory GlobalTheory.KeyPow
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {K : Type} [Field K]
namespace GlobalTheory.KeyPow
theorem _root_.solution {R : Type} [CommRing R] (x : KeyIn R) : KeyPB x x (RingHom.id R) := by
  have e : spMap (RingHom.id R) = 𝟙 (Sp R) := Spec.map_id _
  have e' : spMap (RingHom.id (DualNumber R)) = 𝟙 (Sp (DualNumber R)) := Spec.map_id _
  let L : RigLB x.P.A := ⟨x.P.L, x.rig, x.P.isLB, x.rig_gen⟩
  have : IsMonHom (Iso.refl x.P.A).hom := inferInstanceAs (IsMonHom (𝟙 _))
  refine ⟨𝟙 _, by rw [e]; exact (Category.comp_id _).trans (Category.id_comp _).symm, isoPullId (idIso x.P.L) rfl, rfl,
    RingHom.id _, (isGrpPullback_of_iso (Iso.refl x.P.A)).congr e.symm rfl,
    (isGen_iff _).2 (isoPullId_pgen (idIso_isGen x.P.isLB) rfl), isoPullId_maps (idIso_maps L) rfl e _,
    fun j i h => fn_ext fun y hy => ?_, fun _ => rfl, rfl,
    fun i => by rw [e']; exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
  have hj : y ∈ x.P.L.U (j PUnit.unit) := mem_pull.1 hy.1
  refine (gs_appLE (𝟙 _) _ _ h (𝟙 _) y hy _).trans ?_
  rw [Category.id_comp, gs_compat x.th (𝟙 _) y hj hy.2, gs_mul _ y _ hy, gs_res _ y _ hy]
  exact congrArg (· * _) ((gs_unit _ y _ hy _).trans
    (congrArg Units.val (gw_isoPullId (idIso x.P.L) rfl (𝟙 _) y _ i hj hy.2))).symm
end GlobalTheory.KeyPow
