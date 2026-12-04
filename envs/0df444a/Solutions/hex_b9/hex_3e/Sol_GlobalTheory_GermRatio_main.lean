-- Prove2me | solution 1 for GlobalTheory.GermRatio.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:41.229778+00:00
-- url     : https://prove2.me/submissions/6bfa4cbb-0dda-4493-841b-856dfa6b3e47

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCongr
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
import Definitions.hex_ee.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCastProdAlong
import Theorems.hex_f6.hex_c5.Thm_GlobalTheory_GermRatio_val_eL_ratio
import Theorems.hex_0d.hex_75.Thm_GlobalTheory_GermRatio_trunc_jcN
import Theorems.hex_03.hex_ca.Thm_GlobalTheory_GermRatio_cst_prod_pow
import Theorems.hex_81.hex_7c.Thm_GlobalTheory_GermRatio_val_of_germ
import Theorems.hex_1f.hex_f2.Thm_GlobalTheory_GermRatio_gFK_hom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_11.hex_f8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrRatio_psJet_trunc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_1d.hex_61.Thm_GlobalTheory_ExpansionValueZero_cst_comp
import Theorems.hex_f2.hex_25.Thm_GlobalTheory_GermBasic_gf_ext
import Theorems.hex_01.hex_73.Thm_GlobalTheory_PowGerm_FrameN_pow_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_ad.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_spec
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GCorCut Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermRatio
open GlobalTheory.BoxFamily GlobalTheory.PowGerm.FrameN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {V : Type} [CommRing V]
namespace GlobalTheory.GermRatio
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V] (I : Ideal V) (t : SAB H (Sp V)) (P : PELUnif I t) (d n : ℕ) (xT : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G) (FT : Fin d → PS V 2 d) (act : 𝓞 E → Fin d → PS V 1 d) (tg : Fin d → (Sp (DualNumber V) ⟶ t.G.left)) (uv : Fin d → Fin d → V), IsChartG t (𝟙 (Sp V)) d FT act tg uv xT → ∀ (wPT : PrimTyG t), IsPrimG t wPT → ∀ (D' : DegData V I) (A' : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G' : Over (Sp V)) [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre n) (pA : IsPowPolAV A' P.A n) (pG : IsPowGrp G' t.G n) (U' : Unif I D' A' G') (PU : UnifPowOf pD pA pG U' P.U) (F : Type) [Field F] [Algebra (FractionRing V) F] [Algebra V F] [IsScalarTower V (FractionRing V) F] (q : ℕ) (σ' : U'.toUnifPre.SecGF F q) (h : PS F n d) (eT : ∀ m, FrTyG t (𝟙 (Sp V)) d xT m), (∀ m, (eT m).IsGen) → IsGermN P xT act eT wPT pG PU F q σ' h → ∀ (m : ℕ) (U : (Jet V (Fin 2 × Fin d) m)ˣ), LB.Gen.Corr t.PP.L _ _ _ _ (LB.pullGen t.PP.L _ _ (eT (m + 1)) (homAt (𝟙 (Sp V)) (jetTrunc : Jet V (Fin 2 × Fin d) (m + 1) →ₐ[V] _)).left) (scaleGenG t _ _ (unitΓ U) (eT m)) → psJet m h * ∏ i : Fin n, (jetCopy (S := F) d m i : Jet F (Fin 1 × Fin d) m →ₐ[F] Jet F (Fin n × Fin d) m) (jetCoef (algebraMap V F) (Fin 1 × Fin d) m (jetSubstP m (fun p : Fin 2 × Fin d => (![fun j => MvPolynomial.X ((0 : Fin 1), j), fun j => psIn d m ![0] (act H.w0 j)] : Fin 2 → Fin d → MvPolynomial (Fin 1 × Fin d) V) p.1 p.2) (U : Jet V (Fin 2 × Fin d) m))) ^ q = psJet m h := by
  intro E _ _ _ H V _ _ I t P d n xT FT act tg uv hch wPT _ D' A' G' _ _ pD pA pG U' PU F _ _ _ _ q σ' h eT _ hg m U hU
  obtain ⟨z₁, a₁, b₁, c₁⟩ := val_of_germ hg (m + 1)
  obtain ⟨z₀, a₀, b₀, c₀⟩ := val_of_germ hg m
  let ρ := spMap ((jetTrunc : Jet F (Fin n × Fin d) (m + 1) →ₐ[F] Jet F (Fin n × Fin d) m) :
        Jet F (Fin n × Fin d) (m + 1) →+* Jet F (Fin n × Fin d) m)
  have hf : (ρ ≫ z₁) ≫ (CartesianMonoidalCategory.fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G')).left =
      (𝟙 _ ≫ z₀) ≫ (CartesianMonoidalCategory.fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G')).left := by
    rw [Category.assoc, a₁, Category.id_comp, a₀]
    exact spMap_comp_alg _
  have hz : ρ ≫ z₁ = 𝟙 _ ≫ z₀ := by
    refine GermBasic.gf_ext hf (pow_ext pG _ _ ?_ fun i => ?_)
    · rw [Category.assoc, Category.assoc _ (UnifPre.gFK (R := V) (G := G') F), gFK_hom, ← Category.assoc, hf,
        Category.assoc]
    · have hx : (GermD.ρT (𝟙 (Sp V)) d m).left ≫ (xT (m + 1)).left = (xT m).left := by
        rw [← Over.comp_left, hch.trunc m]
      rw [Category.id_comp, Category.assoc, Category.assoc, b₁, Category.assoc, b₀, jptN, jptN, ← Category.assoc,
        trunc_jcN, Category.assoc, hx]
  refine H1.cst_ext fun y => ?_
  obtain ⟨J, hJ⟩ := exists_good_at P.U.LG.isLB y
  obtain ⟨J', hJ'⟩ := exists_good_at U'.LG.isLB y
  have e₁ := c₁ _ ρ y J J' hJ hJ'
  have e₀ := c₀ _ (𝟙 _) y J J' hJ hJ'
  rw [hz, e₀] at e₁
  have k : cst ρ y (psJet (m + 1) h) = cst (𝟙 _) y (psJet m h) :=
    (H1.gs_spec _ y _).trans (congrArg (cst (𝟙 _) y) (FrRatio.psJet_trunc m h))
  have l := fun i => (congrArg (fun s => val (genCast (congrArg RigLB.L P.bundle).symm _ _
      (eLG t (𝟙 (Sp V)) d xT act eT wPT (m + 1))) s y J) (trunc_jcN F d n m i)).trans
    (val_eL_ratio hch wPT eT m U hU _ (congrArg RigLB.L P.bundle).symm (jcN V F d n m i) y J hJ)
  rw [k, Finset.prod_congr rfl fun i _ => congrArg (· ^ q) (l i)] at e₁
  simp only [Category.id_comp, mul_pow, Finset.prod_mul_distrib, Units.val_mul, ← _root_.mul_assoc] at e₁
  refine Eq.trans ?_ ((Units.mul_left_inj _).1 e₁).symm
  rw [H1.cst_mul, cst_prod_pow, Units.coe_prod]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [Units.val_pow_eq_pow_val]
  refine congrArg (· ^ q) (Eq.trans ?_ (gs_unit _ y ⊤ trivial _))
  exact ((ExpansionValueZero.cst_comp (jcN V F d n m i) _ y _).trans (H1.gs_spec _ y _)).symm
end GlobalTheory.GermRatio
