-- Prove2me | solution 1 for GlobalTheory.UnifUniq.exists_isPullDeg_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:16:04.497786+00:00
-- url     : https://prove2.me/submissions/67248e23-ceba-4a9d-ad28-4be5ec2f6d6b

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisedAbelianSchemesIsoStatement
import Definitions.hex_44.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartIsoIsMonHomAndRigidified
import Definitions.hex_4f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespondStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespondStatement
import Definitions.hex_1f.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IdentificationLinear
import Definitions.hex_ed.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUnique
import Theorems.hex_a1.hex_f3.Thm_GlobalTheory_UnifUniq_exists_cast
import Theorems.hex_92.hex_29.Thm_GlobalTheory_UnifUniq_exists_section
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifUniq
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.UnifUniq
theorem _root_.solution (D D' : DegPre R) (W : (Spec (CommRingCat.of R)).Opens)
    (hW : genericPoint (Spec (CommRingCat.of R)) ∈ W) (ψW : PsiOn D W)
    (e : D'.P.A ≅ (Over.pullback (specOf (RingHom.id R))).obj D.P.A) (he : IsMonHom e.hom)
    (w : LB.Iso D'.P.L (D.P.L.pull (e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R))))) (hw : w.IsGen)
    (hE : eSec D'.P.A ≫ e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R)) = eSec D.P.A)
    (hr : PMaps w (K := PUnit) (fun _ => eSec D'.P.A) (fun _ => eSec D.P.A) (fun _ => 1) D'.rig D.rig (𝟙 _))
    (xe : D'.X ≃+ D.X)
    (hc : ∀ x, (D'.c x).left ≫ e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R)) = (D.c (xe x)).left)
    (hψ : ∀ x, PMaps w (K := PUnit) (fun _ => D'.xK x) (fun _ => D.xK (xe x)) (fun _ => -1) (D'.psi x)
      (D.psi (xe x)) (𝟙 _)) :
    ∃ hD : IsPullDeg (RingHom.id R) D D', hD.e = e ∧ HEq hD.w w ∧ hD.xe = xe := by
  have hs := specOf_id R
  obtain ⟨r, hr₀⟩ := exists_section W hW
  have hE' : eSec D'.P.A ≫ e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R)) =
      specOf (RingHom.id R) ≫ eSec D.P.A := by
    rw [hE, hs]; exact (Category.id_comp _).symm
  have hx : ∀ x, D'.xK x ≫ e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R)) = D.xK (xe x) := fun x => by
    show (jK R ≫ (D'.c x).left) ≫ _ = jK R ≫ (D.c (xe x)).left
    rw [Category.assoc, hc]
  refine ⟨⟨e, he, w, hw, hE', ?_, xe, fun x => ?_, W, ψW, r ≫ (jK R ∣_ W), ?_, fun x => ?_⟩, rfl, HEq.rfl, rfl⟩
  · refine (maps_iff w _ (fun _ => eSec D.P.A) _ D'.rig D.rig (specOf (RingHom.id R)) _
      (rigPull_le (G' := D'.P.A) (G := D.P.A) _ (specOf (RingHom.id R)) hE' D.P.L) (fun _ => rfl)).2 ?_
    have : ∀ q : (𝟙_ (Over (Spec (CommRingCat.of R)))).left ⟶ (𝟙_ (Over (Spec (CommRingCat.of R)))).left, q = 𝟙 _ →
        PMaps w (K := PUnit) (fun _ => eSec D'.P.A) (fun _ => eSec D.P.A) (fun _ => 1) D'.rig D.rig q := by
      rintro _ rfl; exact hr
    exact this _ hs
  · rw [hc]
    exact ((congrArg (· ≫ (D.c (xe x)).left) hs).trans (Category.id_comp _)).symm
  · rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hr₀, hs]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · obtain ⟨b, hb, vb⟩ := exists_cast (K := PUnit) (ε := fun _ => -1)
      (φ' := fun _ => D'.xK x ≫ e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R)))
      (φ := fun _ => D.xK (xe x)) (funext fun _ => hx x) (D.psi (xe x))
    refine ⟨b, fun jN jL => ?_, corr_of_val D.P.isLB fun y J hJ => ?_⟩
    · refine unit_ext fun y hy => ?_
      have v := hψ x _ (𝟙 _) y jN (fun _ => jL)
        (fun k => Set.mem_iInter.1 (GeneratorPullback.mapsAt_le_b _ _ _ _ jN jL hy) k)
        (fun k => Set.mem_iInter.1 (GeneratorPullback.mapsAt_le_a _ _ _ _ jN jL hy) k)
      rw [Category.id_comp, Fintype.prod_unique] at v
      refine (gm_res _ y _ hy _).trans ((hb _ _ y jN).trans (v.trans (Eq.symm ((map_mul _ _ _).trans
        (congrArg₂ (· * ·) ?_ (gm_res _ y _ hy _))))))
      exact (map_zpow _ _ _).trans (congrArg (· ^ (-1 : ℤ)) (gm_pull (𝟙 _) _ y _ hy _))
    · have v := val_corr hJ (ψW.psi_eq (xe x)) r
      rw [val_pull hJ, val_pull hJ, hr₀] at v
      rw [vb, val_pull hJ, Category.id_comp, v]
end GlobalTheory.UnifUniq
