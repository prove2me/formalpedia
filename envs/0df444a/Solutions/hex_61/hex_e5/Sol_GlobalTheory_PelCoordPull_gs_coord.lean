-- Prove2me | solution 1 for GlobalTheory.PelCoordPull.gs_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:17.476639+00:00
-- url     : https://prove2.me/submissions/d8a3ab0b-a874-4bee-a4f1-e98e5866d702

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTripleLinearTorsionIso
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_49.hex_61.Thm_GlobalTheory_PsiEvenPull_app_injective_generic
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_29.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_corr
import Theorems.hex_27.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PelCoordPull
namespace GlobalTheory.PelCoordPull
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {W : (Sp R).Opens} (ψ : PsiOn D W) (χ : D.X) (r : R)
    (j : PUnit → D.P.L.ι) (hj : (⊤ : (Sp R).Opens) ≤ (D.c χ).left ⁻¹ᵁ D.P.L.U (j PUnit.unit))
    (h : jK R ⁻¹ᵁ ⊤ ≤ (LB.LinComb D.P.L (K := PUnit) (fun _ => D.xK χ) (fun _ => -1)).U j)
    (e : ((jK R).app ⊤).hom (DegPre.toOpen (R := R) ⊤ r) =
      ((TK R).left.presheaf.map (homOfLE h).op).hom ((D.psi χ).s j).val)
    {Z : Scheme.{0}} (g : Z ⟶ W.toScheme) (z : Z) :
    (gm g z (LB.wchart D.P.L (fun _ : PUnit => (toUnit (TW W) ≫ D.c χ).left) j) ((ψ.psi χ).s j)).val =
      gs (g ≫ W.ι) z ⊤ (DegPre.toOpen (R := R) ⊤ r) := by
  have mem : ∀ y : W.toScheme, y ∈ LB.wchart D.P.L (fun _ : PUnit => (toUnit (TW W) ≫ D.c χ).left) j := fun y =>
    Set.mem_iInter.2 fun _ => hj (Set.mem_univ (W.ι y))
  have le : LB.wchart D.P.L (fun _ : PUnit => (toUnit (TW W) ≫ D.c χ).left) j ≤ W.ι ⁻¹ᵁ ⊤ := le_top
  have key : ((ψ.psi χ).s j).val = (W.toScheme.presheaf.map (homOfLE le).op).hom
      ((W.ι.app ⊤).hom (DegPre.toOpen (R := R) ⊤ r)) := by
    apply PsiEvenPull.app_injective_generic W
    refine fn_ext fun y hy => (gs_pull (𝟙 _) _ y _ hy _).trans (Eq.trans ?_ (gs_pull (𝟙 _) _ y _ hy _).symm)
    have m₁ := mem ((jK R ∣_ W) y)
    have m₂ : (jK R ⁻¹ᵁ W).ι y ∈ LB.wchart D.P.L (fun _ : PUnit => D.xK χ) j := h trivial
    have k := (gm_pullGen D.P.L _ _ (ψ.psi χ) (jK R ∣_ W) (𝟙 _) y j
        (Set.mem_iInter.2 fun k => Set.mem_iInter.1 m₁ k)).symm.trans
      ((gm_corr D.P.L (ψ.psi_eq χ) (𝟙 _) y (j PUnit.unit) (Set.mem_iInter.2 fun k => Set.mem_iInter.1 m₁ k)
        (Set.mem_iInter.2 fun k => Set.mem_iInter.1 m₂ k)).trans
        (gm_pullGen D.P.L _ _ (D.psi χ) (jK R ⁻¹ᵁ W).ι (𝟙 _) y j (Set.mem_iInter.2 fun k => Set.mem_iInter.1 m₂ k)))
    rw [Category.id_comp, Category.id_comp] at k
    rw [Category.id_comp]
    refine (gs_unit _ y _ m₁ _).trans ((congrArg Units.val k).trans ((gs_unit _ y _ m₂ _).symm.trans
      ((gs_res (jK R ⁻¹ᵁ W).ι y h trivial _).symm.trans ?_)))
    refine (congrArg (gs _ y _) e.symm).trans ((gs_pull _ (jK R) y ⊤ trivial _).trans (Eq.symm ?_))
    refine (gs_res _ y le m₁ _).trans ((gs_pull _ W.ι y ⊤ trivial _).trans ?_)
    rw [morphismRestrict_ι]
  refine (gs_unit g z _ (mem _) _).symm.trans ((congrArg (gs g z _) key).trans ?_)
  exact (gs_res g z le (mem _) _).trans (gs_pull g W.ι z ⊤ trivial _)
end GlobalTheory.PelCoordPull
