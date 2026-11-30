-- Prove2me | solution 1 for GlobalTheory.LN.Cmp.v_rig_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:44.104236+00:00
-- url     : https://prove2.me/submissions/e0a0c909-8fd3-4b8e-9069-487d30ca0669

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_0a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SameB
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Theorems.hex_88.hex_30.Thm_GlobalTheory_LN_Cmp_one_fstG
import Theorems.hex_13.hex_7a.Thm_GlobalTheory_LN_Cmp_one_pG
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_3a.hex_9e.Thm_GlobalTheory_UU_one_left_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN
open GlobalTheory.UU
variable {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] {I : Ideal R} {I' : Ideal V}
  {D : DegPre R} {D' : DegPre V} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {A' : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {G' : Over (Spec (CommRingCat.of V))} [GrpObj G'] [IsCommMonObj G']
open GlobalTheory.LN.Cmp
variable {φ : R →+* V} {U : PreU I D A G} {U' : PreU I' D' A' G'} {F : G'.left ⟶ G.left}
namespace GlobalTheory.LN.Cmp
theorem _root_.solution (C : Cmp φ U U' F) (e : ℕ) {Z : Scheme.{0}} (r : Z ⟶ Spec (CommRingCat.of (V ⧸ I' ^ (e + 1))))
    (z : Z) {J J'} (hJ : Good D.P.L z J) (hJ' : Good D'.P.L z J') :
    val (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig ((r ≫ thick V I' e) ≫ spMap φ) z J =
      gw C.v ((r ≫ thick V I' e) ≫ eSec D'.P.A) z (J (((r ≫ thick V I' e) ≫ spMap φ) ≫ eSec D.P.A))
          (J' ((r ≫ thick V I' e) ≫ eSec D'.P.A)) *
        val (L := D'.P.L) (φ := fun _ : PUnit => eSec D'.P.A) (ε := fun _ => 1) D'.rig (r ≫ thick V I' e) z J' := by
  obtain ⟨JG, hJG⟩ := exists_good_pt U.P.L.isLB z
  obtain ⟨JG', hJG'⟩ := exists_good_pt U'.P.L.isLB z
  have hx'F : (1 : Over.mk r ⟶ thickObj V I' e G').left ≫ (fstG I' e G').left = (r ≫ thick V I' e) ≫ eSec G' :=
    one_fstG I' e G' (Over.mk r)
  have hxF : (1 : Over.mk (r ≫ C.baseMap e) ⟶ thickObj R I e G).left ≫ (fstG I e G).left =
      ((r ≫ thick V I' e) ≫ spMap φ) ≫ eSec G := by
    rw [one_fstG I e G]
    simp only [Over.mk_hom, Category.assoc, C.baseMap_thick]
  have h1 : (1 : Over.mk (r ≫ thick V I' e) ⟶ G').left = (r ≫ thick V I' e) ≫ eSec G' := one_left G' _
  have hF : (1 : Over.mk r ⟶ thickObj V I' e G').left ≫ (fstG I' e G').left ≫ F =
      ((r ≫ thick V I' e) ≫ spMap φ) ≫ eSec G := by
    rw [← Category.assoc, hx'F, ← h1]
    exact one_left_comp C.wL_map.mul (Over.mk (r ≫ thick V I' e))
  have hx'P : (1 : Over.mk r ⟶ thickObj V I' e G').left ≫ (U'.gt e).pG.left = (r ≫ thick V I' e) ≫ eSec D'.P.A :=
    one_pG (U'.gt e) (Over.mk r)
  have hxP : (1 : Over.mk (r ≫ C.baseMap e) ⟶ thickObj R I e G).left ≫ (U.gt e).pG.left =
      ((r ≫ thick V I' e) ≫ spMap φ) ≫ eSec D.P.A := by
    rw [one_pG (U.gt e)]
    simp only [Over.mk_hom, Category.assoc, C.baseMap_thick]
  have hxx : (1 : Over.mk (r ≫ C.baseMap e) ⟶ thickObj R I e G).left ≫ (fstG I e G).left =
      (1 : Over.mk r ⟶ thickObj V I' e G').left ≫ (fstG I' e G').left ≫ F := by
    rw [hxF, hF]
  have ha := (U'.w_vals e (Over.mk r) z JG' J' hJG' hJ' _ (fun _ => rfl)).1
  have hb := (U.w_vals e (Over.mk (r ≫ C.baseMap e)) z JG J hJG hJ _ (fun _ => rfl)).1
  have hc := (C.wL_map.vals (Over.mk (r ≫ thick V I' e)) z JG' JG hJG' hJG _ (fun _ => rfl)).1
  have hd := ((C.lev e Z _ _ hxx).2 z J J' hJ hJ').2
    (JG ((1 : Over.mk (r ≫ C.baseMap e) ⟶ thickObj R I e G).left ≫ (fstG I e G).left))
    (JG' ((1 : Over.mk r ⟶ thickObj V I' e G').left ≫ (fstG I' e G').left)) (hJG _) (hJG' _)
  beta_reduce at ha hb hc
  rw [hx'P, hx'F] at ha
  rw [hxP, hxF] at hb
  rw [hx'P, hxP, hx'F, hxF] at hd
  have hL := one_left_comp C.wL_map.mul (Over.mk (r ≫ thick V I' e))
  rw [hL, h1] at hc
  have hbt : (r ≫ C.baseMap e) ≫ thick R I e = (r ≫ thick V I' e) ≫ spMap φ := by
    simp only [Category.assoc, C.baseMap_thick]
  simp only [Over.mk_hom] at ha hb hc
  rw [hbt] at hb
  rw [hb, hc, ha, ← _root_.mul_assoc, ← hd, _root_.mul_assoc]
end GlobalTheory.LN.Cmp
