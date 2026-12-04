-- Prove2me | solution 1 for GlobalTheory.qkToAkU_of_integral_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:12:49.955953+00:00
-- url     : https://prove2.me/submissions/bbabbf61-1f88-4bf5-aa6e-2e18feb8c83f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_0c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIndepCoords
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_e4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsionStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_IntegralTorsionImage_exists_gen_pull_smul
import Theorems.hex_f4.hex_89.Thm_GlobalTheory_IntegralTorsionImage_exists_translate
import Theorems.hex_a0.hex_19.Thm_GlobalTheory_IntegralTorsionImage_exists_unit_ratio
import Theorems.hex_3e.hex_bd.Thm_GlobalTheory_IntegralTorsionImage_pow_eq_one_of_push
import Theorems.hex_8e.hex_8d.Thm_GlobalTheory_IntegralTorsionImage_translPt_push
import Theorems.hex_9e.hex_71.Thm_GlobalTheory_IntegralTorsionImage_secLin_translate
import Theorems.hex_7f.hex_04.Thm_GlobalTheory_IntegralTorsionImage_unit_of_base
import Theorems.hex_88.hex_47.Thm_GlobalTheory_IntegralTorsionImage_act_through_iso
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_BoxExpansion_pw_trans
import Theorems.hex_a8.hex_c2.Thm_GlobalTheory_BoxTheta_act_val
import Theorems.hex_aa.hex_93.Thm_GlobalTheory_BoxTheta_surj_fst
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_fe.hex_53.Thm_GlobalTheory_T_expandsAt_translate_torsion_alt
import Theorems.hex_97.hex_8d.Thm_GlobalTheory_T_torsionPoint_qk_alt
import Theorems.hex_16.hex_87.Thm_GlobalTheory_expandsG_unique
import Theorems.hex_61.hex_45.Thm_P2M_GlobalTheory_ExpGTrans_fam__eq_f894241187e9
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_b0.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_phi
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_ef.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pw_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding pw pw_trans
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.BoxExpansion IntegralTorsionImage
set_option maxHeartbeats 1000000
namespace GlobalTheory
theorem _root_.solution : Laws → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (I : Ideal R), AdmBase R I → I ≠ ⊤ → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : Unif I D A G) (k : ℕ), 1 ≤ k → ∀ (x : (𝟙_ (Over (Spec (CommRingCat.of R)))) ⟶ G) (gp : GtPt D.toPre (𝟙_ (Over (Spec (CommRingCat.of R))))), x ^ k = 1 → (∀ e : ℕ, ∃ xe : Over.mk (thick R I e) ⟶ (Over.map (thick R I e)).obj (thickObj R I e G), xe ≫ fstG I e G = toUnit _ ≫ x ∧ xe ≫ (U.gt e).pG = toUnit _ ≫ gp.b ∧ ∀ χ, LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ ((U.gt e).t χ) xe.left) (LB.pullGen D.toPre.P.L _ _ (gp.s χ) (toUnit (Over.mk (thick R I e))).left)) → ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (p : QkPt D.toPre F k) (xF : TFK (R := R) F ⟶ A.A), p.y = 0 → GtPt.IsPullF F (toUnit (TF (R := R) F)).left gp p.g → xF.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) = (toUnit (TF (R := R) F) ≫ x).left → QkToAkU U.toUnifPre F k p xF := by
  intro hL R _ _ _ I hR hI D A G _ _ U k hk x gp hx hm F _ _ p xF hy hp hxF w hw
  have hG : GlobalFnsSt := hL.globalFns
  obtain ⟨hb, -⟩ := T.torsionPoint_qk_alt hG R I hR hI D A G U.toUnifPre k x gp hx hm
  obtain ⟨ν, uL, uM, hν, huL, huM, hE⟩ := T.expandsAt_translate_torsion_alt hG R I hR hI D A G U.toUnifPre k x gp hx hb hm
  have := U.gen_hom
  have : IsMonHom U.gen.symm.hom := inferInstanceAs (IsMonHom U.gen.inv)
  have gpb : IsGrpPullback A.A G (jK R) (U.gen.inv.left ≫ pullback.fst G.hom (jK R)) :=
    ((isGrpPullback_of_iso U.gen.symm).comp (isGrpPullback_pullback G (jK R))).congr (Category.id_comp _) rfl
  have hx' : xF.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) = (TFK (R := R) F).hom ≫ jK R ≫ x.left :=
    hxF.trans (Category.assoc _ _ _)
  refine ⟨pow_eq_one_of_push gpb x xF hx' hx, fun θ hθ => ?_⟩
  subst hθ
  have tp := translPt_push gpb x θ.pt hx'
  have ih : U.gen.inv.left ≫ U.gen.hom.left = 𝟙 _ := congrArg Over.Hom.left U.gen.inv_hom_id
  let ψ : Fin 2 → ((TFK (R := R) F ⊗ A.A).left ⟶ ((Over.pullback (jK R)).obj G).left) :=
    ![(snd (TFK (R := R) F) A.A).left ≫ U.gen.inv.left, (translPt A.A θ.pt).left ≫ U.gen.inv.left]
  obtain ⟨t₂, ht₂, vt₂⟩ := exists_gen_pull_smul uL huL
    ((snd (TFK (R := R) F) A.A).left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R))
    (fun i => ψ i ≫ pullback.fst G.hom (jK R)) (Fin.forall_fin_two.2
      ⟨(Category.assoc _ _ _).trans (Category.comp_id _).symm, (Category.assoc _ _ _).trans tp⟩) 1
  obtain ⟨u, hu⟩ := exists_unit_ratio A.isLB U.LG.isLB hw ψ
    (φ₁ := ![(snd (TFK (R := R) F) A.A).left, (translPt A.A θ.pt).left]) (Fin.forall_fin_two.2
      ⟨((Category.assoc _ _ _).trans ((congrArg _ ih).trans (Category.comp_id _))).symm,
        ((Category.assoc _ _ _).trans ((congrArg _ ih).trans (Category.comp_id _))).symm⟩) (fun _ => rfl) θ.isGen ht₂
  obtain ⟨a, b, ha, hb'⟩ := unit_of_base (F := F) (π := (fst (TFK (R := R) F) A.A).left)
    (BoxTheta.surj_fst hG A.isAb _) (lift (𝟙 (TFK (R := R) F)) (1 : _ ⟶ A.A)).left
    (congrArg Over.Hom.left (lift_fst (𝟙 (TFK (R := R) F)) (1 : _ ⟶ A.A))) u
  obtain ⟨w', hw', vw'⟩ := exists_gen_pull_smul ν hν (toUnit (TF (R := R) F)).left (DegPre.lineφ D.toPre F p.g.b)
    (Fin.forall_fin_two.2 ⟨rfl, hp.1⟩) b
  refine ⟨w', hw', ?_⟩
  rintro t t' s s' ⟨σF, hR₁, n, c, σ, f, hA, hs, hf⟩ ⟨σF', hR₂, hE'⟩ hact
  obtain ⟨s₂, hs₂⟩ := exists_phi hG p w' hw' D.tau_bimult s
  choose σ' hσ' using fun i => exists_translate U.LG.isLB (𝟙 G * (toUnit G ≫ x)).left uL huL (fun V _ q => by
    rw [Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, Category.comp_id]
    exact congrArg _ (zpow_neg _ _)) (σ i)
  choose f' hf' using fun i α => exists_translate D.toPre.P.isLB
    (𝟙 D.toPre.P.A * (toUnit D.toPre.P.A ≫ gp.b)).left (uM α) (huM α).1 (fun V _ q =>
      prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := V) _ rfl (prod_neg _ _ rfl)) (f i α)
  obtain rfl : s' = s₂ := by
    refine expandsG_unique R I hR D A G U.toUnifPre k F σF' s' s₂ hE'
      ⟨n, fun i => a * c i, σ', f', fun i e => hE _ _ _ _ (hσ' i) (hf' i) e (hA i e), ?_, fun α => ?_⟩
    · let τ : UnifPre.GF (G := G) F ⟶ UnifPre.GF (G := G) F :=
        lift (fst _ _) (U.toUnifPre.genF F ≫ translPt A.A θ.pt ≫ U.gen.inv)
      have e₀ : (U.toUnifPre.genF F).left ≫ ψ 0 = (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left :=
        congrArg Over.Hom.left (show U.toUnifPre.genF F ≫ snd _ _ ≫ U.gen.inv = snd _ _ by simp)
      have e₁ : (U.toUnifPre.genF F).left ≫ ψ 1 =
          τ.left ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left :=
        congrArg Over.Hom.left (lift_snd (fst _ _) (U.toUnifPre.genF F ≫ translPt A.A θ.pt ≫ U.gen.inv)).symm
      have e₂ : τ ≫ U.toUnifPre.genF F = U.toUnifPre.genF F ≫ translT A.A θ.pt := by
        ext1 <;> simp [τ, translT]
      have e₃ : (U.toUnifPre.genF F).left ≫ (snd (TFK (R := R) F) A.A).left ≫ U.gen.inv.left ≫
          pullback.fst G.hom (jK R) = UnifPre.gFK (G := G) F := by
        rw [UnifPre.gFK, ← e₀]; simp only [ψ, Matrix.cons_val_zero, Category.assoc]
      have e₄ : (U.toUnifPre.genF F).left ≫ (fst (TFK (R := R) F) A.A).left =
          (fst (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left := congrArg Over.Hom.left (lift_fst _ _)
      refine secLin_translate U.LG.isLB (τ' := τ.left) ?_ (congrArg Over.Hom.left (lift_fst _ _)) a hσ' hs
        fun y J hJ => ?_
      · rw [← e₃, Category.assoc (U.toUnifPre.genF F).left, ← tp, e₃, UnifPre.gFK, ← Category.assoc, ← e₁]
        simp only [ψ, Matrix.cons_val_one, Matrix.cons_val_zero, Category.assoc]
      · refine (act_through_iso A.isLB (congrArg Over.Hom.left e₂) e₀ e₁ hR₁ hR₂ y hJ _ _
          (fun J₁ hJ₁ => BoxTheta.act_val θ t t' hact _ y hJ₁) (fun J₁ hJ₁ => hu _ _ y J₁ J hJ₁ hJ)).trans ?_
        rw [vt₂ _ _ y J hJ, map_one, _root_.one_mul, Units.val_mul, ha, e₃, e₄]
    · have e₁ : DegPre.trPt D.toPre F p.g.b ≫ DegPre.prB D.toPre F =
          DegPre.prB D.toPre F ≫ (𝟙 D.toPre.P.A * (toUnit D.toPre.P.A ≫ gp.b)) := by
        have e : p.g.b = toUnit _ ≫ gp.b := Over.OverMorphism.ext hp.1
        rw [tr_pr, MonObj.comp_mul, Category.comp_id, e, ← Category.assoc, ← Category.assoc, comp_toUnit, comp_toUnit]
      have e₂ := congrArg Over.Hom.left e₁
      have hα : α + p.y = α := by rw [hy, add_zero]
      obtain ⟨v, hv, vv⟩ := exists_gen_pull_smul (uM α) (huM α).1 (DegPre.prB D.toPre F).left
        (DegPre.phiφ D.toPre F p.y α p.g.b) (by
          rintro (i | i)
          · exact (congrArg (fun β => DegPre.famφ D.toPre F β i) hα).trans (GC.famφ_eq D.toPre F α i)
          · exact (congrArg _ (GC.famφ_eq D.toPre F α i)).trans ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) e₂).trans (Category.assoc _ _ _))))
        (pullU (fst (TF (R := R) F) D.toPre.P.A).left ⊤ b)
      have hc : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ v (DegPre.zF D.toPre F).left)
          (LB.mulGen D.toPre.P.L _ _ _ _ (p.g.s α) w') := corr_of_val D.toPre.P.isLB fun y J hJ => by
        have z₁ : (DegPre.zF D.toPre F).left ≫ (fst (TF (R := R) F) D.toPre.P.A).left = 𝟙 _ :=
          congrArg Over.Hom.left (lift_fst _ _)
        have z₂ : (DegPre.zF D.toPre F).left ≫ (DegPre.prB D.toPre F).left =
            (toUnit (TF (R := R) F)).left ≫ eSec D.toPre.P.A := congrArg Over.Hom.left (lift_snd _ _)
        have c₁ := val_corr hJ (huM α).2 (toUnit (TF (R := R) F)).left
        have c₂ := val_corr hJ (hp.2 α) (𝟙 _)
        rw [val_pull hJ, val_mul hJ] at c₁
        rw [val_pull hJ, Category.id_comp] at c₂
        rw [val_pull hJ, vv _ _ y J hJ, val_mul hJ, vw' _ _ y J hJ, Category.id_comp, Category.id_comp, z₂, c₁, c₂,
          mul_left_comm]
        refine congrArg _ (congrArg (· * _) ?_)
        exact (gm_pull _ _ y ⊤ trivial b).trans (by rw [z₁])
      refine secLin_translate D.toPre.P.isLB e₂ (congrArg Over.Hom.left (tr_fst D.toPre F p.g.b)) a
        (fun i => hf' i α) (hf α) fun y J hJ => ?_
      have h₁ := hs₂ α α hα _ (𝟙 _) y J hJ
      rw [← (gen_phi hG p w' hw' α).2 v hv hc _ (𝟙 _) y J hJ, vv _ _ y J hJ, Category.id_comp, Over.id_left,
        Category.id_comp, Units.val_mul] at h₁
      refine h₁.trans (congrArg _ (congrArg (· * _) ?_))
      exact (congrArg Units.val (gm_pull _ _ y ⊤ trivial b)).trans ((hb' _ _ y).trans (by rw [Category.id_comp]))
  exact (phiRel_iff hG p w' hw' s s').2 hs₂
end GlobalTheory
