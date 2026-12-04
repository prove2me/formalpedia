-- Prove2me | solution 1 for GlobalTheory.PelCoordPull.exists_pelUnif_psiCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:12:47.538555+00:00
-- url     : https://prove2.me/submissions/193e3555-e749-4a0c-9b2a-27e6b0c7c872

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
import Theorems.hex_43.hex_4f.Thm_GlobalTheory_PelCoordPull_nonempty_psiOn
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_PelCoordPull_psiCoord_pull
import Theorems.hex_5b.hex_aa.Thm_GlobalTheory_PelCoordPull_dim_eq
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_3b.hex_b5.Thm_GlobalTheory_PELOfUnif_exists_oAct_unif
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_1a.hex_6d.Thm_GlobalTheory_PsiSpread_nonempty_psiOn
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_90.hex_bf.Thm_GlobalTheory_ThetaBaseChange_grp_generic
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_42.hex_54.Thm_GlobalTheory_unifBaseChange
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_cf.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_rigIso_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R] (R' : Type) [CommRing R'] [IsDomain R'] [IsLocalRing R'] [CharZero R'] (φ : R →+* R') (t : SAB H (Sp R)) (t' : SAB H (Sp R')) (_ : SABMap t' t (spMap φ)) (U : PELUnif (maximalIdeal R) t) (W : Set (Sp R)), IsNoetherianRing R → IsIntegrallyClosed R → IsAdicComplete (maximalIdeal R) R → IsNoetherianRing R' → IsIntegrallyClosed R' → IsAdicComplete (maximalIdeal R') R' → (∀ a ∈ maximalIdeal R, φ a ∈ maximalIdeal R') → IsOpen W → W ⊆ abLocus t.G → (∀ y, PsiUnitOn U.D.toPre y W) → (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum R) ∈ W → (∃ P : PolAV (Sp (FractionRing R')), ∃ gen : (Over.pullback (jK R')).obj t'.G ≅ P.A, IsMonHom gen.hom ∧ ∃ w : LB.Iso (P.L.pull gen.hom.left) (t'.PP.L.pull (pullback.fst t'.G.hom (jK R'))), w.IsGen) → ∃ (U' : PELUnif (maximalIdeal R') t') (e : U.D.toPre.X ≃ₗ[𝓞 E] U'.D.toPre.X), ∀ χ r, PsiCoord U.D.toPre χ r → ∃ u : R'ˣ, PsiCoord U'.D.toPre (e χ) (u * φ r) := by
  intro E _ _ _ H R _ _ _ _ R' _ _ _ _ φ t t' m U W n₁ n₂ n₃ n₁' n₂' n₃' hφ hWo _ hψ hker ⟨A', eA, mE, wA₀⟩
  letI := H.starRing
  obtain ⟨-, -, -, h4, h5⟩ := GlobalTheory.firstFiveLaws
  have hR : AdmBase R (maximalIdeal R) := ⟨n₁, inferInstance, n₂, n₃⟩
  have hR' : AdmBase R' (maximalIdeal R') := ⟨n₁', inferInstance, n₂', n₃'⟩
  have hI : (maximalIdeal R).map φ ≤ maximalIdeal R' := Ideal.map_le_iff_le_comap.2 hφ
  obtain ⟨bc, mbc, hbc⟩ := grpPullback_iso m.cart (isGrpPullback_pullback t.G (spMap φ))
  obtain ⟨wL, heL, gL, rL⟩ := rigIso_congr U.bundle m.cm m.lin hbc (e := specOf φ) m.base.symm
  have hgen : (specOf φ).base (genericPoint (Spec (CommRingCat.of R'))) ∈ (⟨W, hWo⟩ : (Sp R).Opens) := by
    have : (specOf φ).base (genericPoint (Spec (CommRingCat.of R'))) =
        (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum R) := by
      rw [genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext rfl
    rw [this]; exact hker
  have gpA : IsGrpPullback A'.A t'.G (jK R') (eA.inv.left ≫ pullback.fst t'.G.hom (jK R')) := by
    have : IsMonHom eA.symm.hom := by show IsMonHom eA.inv; infer_instance
    exact ((isGrpPullback_of_iso eA.symm).comp (isGrpPullback_pullback t'.G (jK R'))).congr
      (Category.id_comp _) rfl
  have dA : A'.g = U.A.g := dim_eq t U.A A' (ThetaBaseChange.grp_generic U.U.toUnifPre).1 (gpA.comp m.cart).1
  have wA : LBIso (A'.L.pull eA.hom.left) (U.U.LG.L.pull (pullback.fst t'.G.hom (jK R') ≫
      bc.hom.left ≫ pullback.fst t.G.hom (specOf φ))) :=
    LBIso.trans (pull_isLB A'.isLB _) (pull_isLB t'.PP.isLB _) (pull_isLB U.U.LG.isLB _) wA₀
      (LBIso.chartPull (Geo.Tor.chartPullPull t'.PP.L _ _ rfl)
        (chartPullSame U.U.LG.L _ (fun _ => bc.hom.left ≫ pullback.fst t.G.hom (specOf φ)) _ _ fun _ => rfl) ⟨wL, gL⟩)
  obtain ⟨D', hD, U', hLG, -, hPU⟩ := h4.unifBaseChange R R' _ _ hR hR' φ hI U.D U.A t.G t.semi U.U ⟨W, hWo⟩
    (nonempty_psiOn U.D.toPre ⟨W, hWo⟩ ⟨_, hker⟩ hψ) hgen t'.G bc mbc A' dA eA mE wA t'.PP wL heL gL rL
  obtain ⟨oA', extA⟩ := PELOfUnif.exists_oAct_unif U'.toUnifPre t'.act.toRingAct (by rw [hLG]; exact t'.adj)
  obtain ⟨mod', oD', xl, -, lin', w0'⟩ := h5.oLinBaseChange R R' _ _ hR hR' φ U.D U.A t.G U.U t'.G bc mbc
    A' D' hD U' hPU (𝓞 E) U.oD U.oA t.act.toRingAct U.lin t'.act.toRingAct (fun x => by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · have a : ((Over.pullback (specOf φ)).map (t.act.toRingAct.act x)).left ≫ pullback.fst t.G.hom (specOf φ) =
            pullback.fst t.G.hom (specOf φ) ≫ (t.act.act x).left := pullback.lift_fst _ _ _
        rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, a, ← Category.assoc bc.hom.left]
        exact (congrArg (_ ≫ ·) hbc).trans ((m.act x).trans (congrArg (· ≫ _) hbc.symm))
      · exact (Over.w _).trans (Over.w _).symm) oA' extA
  let P' : PELUnif (maximalIdeal R') t' :=
    { D := D', mod := mod', oD := oD', A := A', oA := oA', U := U', bundle := hLG, lin := lin', w0 := w0' H.w0 U.w0 }
  let xe : D'.toPre.X ≃ₗ[𝓞 E] U.D.toPre.X := { hD.xe with map_smul' := xl }
  refine ⟨P', xe.symm, fun χ r hr => psiCoord_pull hD (xe.symm χ) r ?_⟩
  have e : hD.xe (xe.symm χ) = χ := xe.apply_symm_apply χ
  rwa [e]
end GlobalTheory.PelCoordPull
