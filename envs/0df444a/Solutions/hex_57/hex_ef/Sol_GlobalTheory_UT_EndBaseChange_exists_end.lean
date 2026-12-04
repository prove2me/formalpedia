-- Prove2me | solution 1 for GlobalTheory.UT.EndBaseChange.exists_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:13:26.966828+00:00
-- url     : https://prove2.me/submissions/66d0be0b-a4d6-43fe-9fdd-383a1b355374

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformizationEndomorphismOfLinear
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Theorems.hex_c3.hex_c6.Thm_GlobalTheory_UT_EndBaseChange_cancel_iff
import Theorems.hex_e5.hex_bb.Thm_GlobalTheory_UT_EndBaseChange_exists_u
import Theorems.hex_0b.hex_30.Thm_GlobalTheory_UT_EndBaseChange_act_iff
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_46.hex_4b.Thm_GlobalTheory_PullLinear_act_proj
import Theorems.hex_3f.hex_21.Thm_GlobalTheory_PullLinear_char_eq
import Theorems.hex_d1.hex_07.Thm_GlobalTheory_PullLinear_exists_point
import Theorems.hex_1d.hex_0b.Thm_GlobalTheory_PullLinear_ext_of_iso_pullback
import Theorems.hex_e6.hex_a0.Thm_GlobalTheory_PullLinear_ext_of_pullback
import Theorems.hex_63.hex_bd.Thm_GlobalTheory_PullLinear_map_left_fst
import Theorems.hex_23.hex_94.Thm_GlobalTheory_PullLinear_pG_left
import Theorems.hex_02.hex_53.Thm_GlobalTheory_PullLinear_torusEndOf_iff
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_99.hex_94.Thm_GlobalTheory_UT_OLinEnd_exists_u
import Theorems.hex_8d.hex_e8.Thm_GlobalTheory_isPullUnif_iff_stalks
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_a3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_O__comp_24bcd133e28a
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.EndBaseChange
open GlobalTheory.ArcPull GlobalTheory.PullLinear
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
set_option maxHeartbeats 800000
namespace GlobalTheory.UT.EndBaseChange
theorem _root_.solution {I : Ideal R} {I' : Ideal R'} {φ : R →+* R'} {D : DegData R I} {D' : DegData R' I'}
    (hD : IsPullDeg φ D.toPre D'.toPre) {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
    {A' : PolAV (Spec (CommRingCat.of (FractionRing R')))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G'] [IsCommMonObj G']
    {bc : G' ≅ (Over.pullback (specOf φ)).obj G} {U : Unif I D A G} {U' : Unif I' D' A' G'}
    (hU : IsPullUnif φ hD bc U U') (E : EndU U.toUnifPre) (aG : G' ⟶ G') [haG : IsMonHom aG]
    (hG : aG ≫ bc.hom = bc.hom ≫ (Over.pullback (specOf φ)).map E.aG) :
    ∃ E' : EndU U'.toUnifPre, E'.aG = aG ∧ (∀ χ, hD.xe (E'.h χ) = E.h (hD.xe χ)) ∧
      ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F] g₁ g₂ g₁' g₂',
        IsPullGtF φ hD F g₁ g₁' → IsPullGtF φ hD F g₂ g₂' → (E.Act g₁ g₂ ↔ E'.Act g₁' g₂') := by
  obtain ⟨wL, -, he, -, H⟩ := (isPullUnif_iff_stalks R R' I I' φ D D' hD A A' G G' bc U U').1 hU
  choose h hf hpt _hw using H
  have := E.homB
  have := hD.e_hom
  have := U'.gen_hom
  obtain ⟨aB, homB, hB⟩ : ∃ aB : D'.toPre.P.A ⟶ D'.toPre.P.A, IsMonHom aB ∧
      aB ≫ hD.e.hom = hD.e.hom ≫ (Over.pullback (specOf φ)).map E.aB :=
    ⟨hD.e.hom ≫ (Over.pullback (specOf φ)).map E.aB ≫ hD.e.inv, inferInstance, by simp⟩
  have hB' : aB.left ≫ proj hD = proj hD ≫ E.aB.left := act_proj _ hD.e.hom hB
  obtain ⟨h', hx⟩ : ∃ h' : D'.toPre.X →+ D'.toPre.X, ∀ χ, hD.xe (h' χ) = E.h (hD.xe χ) :=
    ⟨hD.xe.symm.toAddMonoidHom.comp (E.h.comp hD.xe.toAddMonoidHom), fun χ => hD.xe.apply_symm_apply _⟩
  choose u hu vu using fun χ => exists_u hD hB' (h' χ) χ (hx χ) (E.u (hD.xe χ)) (E.u_norm _)
  have hact : ∀ e : ℕ, ((Over.pullback (thick R' I' e)).map aG).left ≫ h e =
      h e ≫ ((Over.pullback (thick R I e)).map E.aG).left := by
    intro e
    have hf' : h e ≫ pullback.fst G.hom (thick R I e) = pullback.fst G'.hom (thick R' I' e) ≫
      bc.hom.left ≫ pullback.fst G.hom (specOf φ) := hf e
    have : IsClosedImmersion (thick R I e) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    have hmono : Mono (pullback.fst G.hom (thick R I e)) := inferInstance
    rw [← cancel_mono (pullback.fst G.hom (thick R I e)), Category.assoc, Category.assoc, map_left_fst,
      ← Category.assoc (h e), hf', ← Category.assoc, map_left_fst, Category.assoc,
      act_proj _ bc.hom hG, Category.assoc, Category.assoc, Category.assoc]
  have k : ∀ {S : Type} [CommRing S] [IsDomain S] {J : Ideal S} {E : DegPre S} {e : ℕ}
      {K : Over (Spec (CommRingCat.of S))} [GrpObj K] [IsCommMonObj K] (g : GtCoord J E e K)
      (u : E.P.A ⟶ E.P.A), (g.q ≫ (Over.pullback (thick S J e)).map u).left ≫
        pullback.fst E.P.A.hom (thick S J e) = g.pG.left ≫ u.left := by
    intro S _ _ J E e K _ _ g u
    rw [Over.comp_left, Category.assoc, map_left_fst, pG_left, Category.assoc]
  have k₂ : ∀ e, (Over.map (thick R' I' e)).map ((Over.pullback (thick R' I' e)).map aG) ≫
      (U'.gt e).pG = (U'.gt e).pG ≫ aB := by
    intro e
    have k₁ : ((Over.pullback (thick R I e)).map E.aG).left ≫ (U.gt e).pG.left =
        (U.gt e).pG.left ≫ E.aB.left := by
      rw [← k, ← E.q_lin e]
      exact (Category.assoc _ _ _).symm
    refine ext_of_iso_pullback _ hD.e ?_
    change (((Over.pullback (thick R' I' e)).map aG).left ≫ (U'.gt e).pG.left) ≫ _ =
      ((U'.gt e).pG.left ≫ aB.left) ≫ _
    rw [Category.assoc, Category.assoc, act_proj _ hD.e.hom hB, (hpt e).1,
      ← Category.assoc (U'.gt e).pG.left, (hpt e).1, ← Category.assoc, hact, Category.assoc,
      Category.assoc, k₁]
  have hq : ∀ e : ℕ, (Over.pullback (thick R' I' e)).map aG ≫ (U'.gt e).q =
      (U'.gt e).q ≫ (Over.pullback (thick R' I' e)).map aB := by
    intro e
    refine ext_of_pullback _ ?_
    rw [k, Over.comp_left, Category.assoc]
    exact congrArg (·.left) (k₂ e)
  refine ⟨{ aG := aG, aA := U'.gen.inv ≫ (Over.pullback (jK R')).map aG ≫ U'.gen.hom, aB := aB, homG := haG,
            homA := inferInstance, homB := homB, h := h', ext := by simp, q_lin := hq, i_lin := fun e => ?_,
            u := u, u_norm := hu, t_lin := fun e χ Z x z J' hJ' => ?_ }, rfl, hx,
    fun F _ _ _ g₁ g₂ g₁' g₂' h₁ h₂ => act_iff hD hB' hx E.u u vu h₁ h₂⟩
  · obtain ⟨t, ht, hi⟩ := E.i_lin e
    have hk : ((U'.gt e).i ≫ (Over.pullback (thick R' I' e)).map aG) ≫ (U'.gt e).q =
        toUnit _ ≫ η[thickObj R' I' e D'.toPre.P.A] := by
      rw [Category.assoc, hq, ← Category.assoc, (U'.gt e).isKernel.w, Category.assoc,
        IsMonHom.one_hom]
    have hi' := (U'.gt e).isKernel.lift_fst _ _ hk
    generalize (U'.gt e).isKernel.lift _ _ hk = t' at hi'
    refine ⟨t', ?_, hi'.symm⟩
    obtain ⟨s, τ, hτ⟩ := exists_point (U.gt e) (U'.gt e) (hpt e).1 ((hpt e).2 0).1 (𝟙 _)
    have hτ' : ((τ ≫ t) ≫ (U.gt e).i).left = (t' ≫ (U'.gt e).i).left ≫ h e := by
      rw [Category.assoc, ← hi, ← Category.assoc, Over.comp_left, hτ, hi', Category.id_comp,
        Over.comp_left, Category.assoc, Category.assoc, hact]
    intro χ
    refine unit_ext fun z _ => ?_
    have e₁ := char_eq (U.gt e) (U'.gt e) hD.w ((hpt e).2 χ).1 ((hpt e).2 χ).2 t' (τ ≫ t) hτ' z
    have e₂ := char_eq (U.gt e) (U'.gt e) hD.w ((hpt e).2 (h' χ)).1 ((hpt e).2 (h' χ)).2 (𝟙 _) τ hτ z
    have e₃ := (torusEndOf_iff _ _ t).1 ht _ τ.left z (hD.xe χ)
    rw [hx] at e₂
    refine ((gm_res (𝟙 _) z (V := ⊤) _ trivial _).trans (gm_pull (𝟙 _) t'.left z ⊤ trivial _)).trans ?_
    rw [Category.id_comp]
    exact e₁.symm.trans (e₃.trans e₂)
  · obtain ⟨J, hJ⟩ := DegPull.exists_good' D.toPre.P.isLB z
    have e₁ := pmaps_om ((hpt e).2 χ).1 ((hpt e).2 χ).2 (x ≫ ((Over.pullback (thick R' I' e)).map aG).left) z hJ hJ'
    have e₂ := pmaps_om ((hpt e).2 (h' χ)).1 ((hpt e).2 (h' χ)).2 x z hJ hJ'
    have e₃ := vu χ _ (U'.gt e).pG Z x z J J' hJ hJ'
    have e₄ := E.t_lin e (hD.xe χ) Z (x ≫ h e) z J hJ
    have a₁ : (x ≫ h e) ≫ ((Over.pullback (thick R I e)).map E.aG).left =
        (x ≫ ((Over.pullback (thick R' I' e)).map aG).left) ≫ h e := by
      rw [Category.assoc, Category.assoc, hact]
    have a₂ : (x ≫ h e) ≫ (U.gt e).pG.left = (x ≫ (U'.gt e).pG.left) ≫ proj hD :=
      (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (hpt e).1.symm).trans (Category.assoc _ _ _).symm)
    have a₃ : ∀ κ, (x ≫ ((Over.pullback (thick R' I' e)).map aG).left) ≫ D'.toPre.Oφ (U'.gt e).pG χ κ =
        x ≫ D'.toPre.Oφ ((U'.gt e).pG ≫ aB) χ κ := fun κ => (Category.assoc _ _ _).trans (congrArg (x ≫ ·)
      ((WeightPf.Oφ_comp ((Over.map (thick R' I' e)).map ((Over.pullback (thick R' I' e)).map aG)) (U'.gt e).pG χ κ).trans
        (congrArg (D'.toPre.Oφ · χ κ) (k₂ e))))
    rw [hx] at e₂
    refine (cancel_iff _ _ _ _ _).1 (Eq.trans (Eq.trans ?_ e₄) (congrArg₂ (· * ·) e₂
      ((congrArg (fun q => val (E.u (hD.xe χ)) q z J) a₂).trans e₃)))
    refine Eq.trans ?_ (e₁.symm.trans (congrArg (fun q => val ((U.gt e).t (hD.xe χ)) q z J) a₁.symm))
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun κ _ => congrArg (om hD.w z J J' · ^ Oinvε κ) (a₃ κ).symm) rfl
end GlobalTheory.UT.EndBaseChange
