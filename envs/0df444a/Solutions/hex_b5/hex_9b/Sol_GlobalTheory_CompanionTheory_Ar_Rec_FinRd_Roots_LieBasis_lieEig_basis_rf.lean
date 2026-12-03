-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.LieBasis.lieEig_basis_rf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:33:40.45952+00:00
-- url     : https://prove2.me/submissions/90a019bf-f8cf-45d7-8562-a0452bccff0b

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_53.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecFracExt
import Definitions.hex_65.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameFinalStatement
import Definitions.hex_6e.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointAbelianMapCompatStatement
import Definitions.hex_e0.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrPullbackSemiabelianStatement
import Definitions.hex_da.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorLieModelLiftStatement
import Definitions.hex_bc.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLieModelCompleteDvrStatement
import Definitions.hex_8c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapLieModelEigenFrameStatement
import Definitions.hex_fb.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapLieModelLatticeStatement
import Definitions.hex_2e.hex_d7.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LinearIndependentAndExistsTriInLieEigEqSpan
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LieFib_valAt_base
import Theorems.hex_02.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_base
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_8c.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_LieBasis_CombVal_base_eq
import Theorems.hex_03.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_LieBasis_base_eq
import Theorems.hex_7c.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_LieBasis_isComb_cast
import Theorems.hex_79.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Small_GenFrame_rdHom_apply
import Theorems.hex_8c.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Small_embK_labelC
import Theorems.hex_f1.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Small_labelFin_val
import Theorems.hex_8c.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Small_ptF_snd
import Theorems.hex_6f.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_lieLat_fibAt_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_60.hex_3e.Thm_GlobalTheory_T_abelian_map_lie_model_eigen_frame
import Theorems.hex_7d.hex_73.Thm_GlobalTheory_T_abelian_map_lie_model_lattice
import Theorems.hex_95.hex_56.Thm_GlobalTheory_T_complete_dvr_pullback_semiabelian
import Theorems.hex_f7.hex_2a.Thm_GlobalTheory_T_eigen_lie_model_complete_dvr
import Theorems.hex_d0.hex_c4.Thm_GlobalTheory_T_frame_point_abelian_map_compat
import Theorems.hex_7e.hex_31.Thm_GlobalTheory_T_root_origin_generic_frame_final
import Theorems.hex_d3.hex_49.Thm_GlobalTheory_T_tangent_vector_lie_model_lift
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e9.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_base_eq
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Small.GenFrame.rdHom_apply
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Small.labelFin_val
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.LieBasis
open Limits
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.LieBasis
theorem _root_.solution : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (SS : Finset ℕ) (RM : Top.RootModel (CMType H) (Dw.p + Dw.q)) (Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))) (Fx : FixedData Y Sys) (Or : RootOrigin Y SS RM Fx) (Fr : Small.GenFrame Or) (A : Subring RM.Ω) (p : ℕ) [Fact p.Prime] (z : (Σ k, RM.ι k) → PadicAlgCl p) (ev : A →+* PadicAlgCl p), z ∈ Small.algPts p (mCoordIdeal RM.y) → (∀ x : A, Small.HasVal RM.y 0 (x : RM.Ω) z (ev x)) → FinRd.GoodRing Fr A → ∀ (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (y : IntFr Xo c T io) (evT : A →+* T.Fr) (zT : letI := io.toAlgebra; FrPt Xo c T.Fr) (t : Ix Dw → T.Frˣ), FinRd.IsIntPt Fr A ev la T io e y evT zT t → ∀ (zV : Spec (CommRingCat.of T.V) ⟶ Or.𝔐.X), FinRd.Roots.ReadsPt Or.𝔐.ξ A T evT zV → ∀ (EC : Type) [AddCommGroup EC] [Module T.Fr EC] [Module T.V EC] [IsScalarTower T.V T.Fr EC] (MC : LieModel Or.𝔐.t.G (FinRd.Roots.gen T zV) EC) (ρC : 𝓞 E →+* Module.End T.Fr EC), MC.IsActOf Or.𝔐.t.act.act ρC → ∀ (s : CMType H ⊕ CMType H) (u : Fin (labelRk Dw s) → EC) (σ : 𝓞 E →+* T.V), (∀ i, FinRd.Roots.IsFrameVec Or io zT MC (u i) s i) → (∀ a, GlobalTheory.CompanionTheory.Ar.ValAt Or.𝔐.ξ zV (Or.𝔐.emb s a) (σ a)) → LinearIndependent T.Fr u ∧ ∃ yb : Fin (labelRk Dw s) → EC, FinRd.Roots.TriIn u (fun i => (t (Small.labelIx Dw ⟨s, i⟩) : T.Fr)) yb ∧ FinRd.Roots.lieEig Or MC ρC σ = Submodule.span T.V (Set.range yb) := by
  intro hGiven E _ _ _ H Dw l Xo c O _ β Y SS RM Sys Fx Or Fr A p _ z ev hz hval hA la T io e y evT zT t hI zV hR EC _ _ _ _ MC ρC hρ s u σ hu hσ
  letI := io.toAlgebra
  obtain ⟨hp, hOver, hAlg, hphi, hcst, hnorm, hsp, hBor⟩ := hI
  have hI' : FinRd.IsIntPt Fr A ev la T io e y evT zT t := ⟨hp, hOver, hAlg, hphi, hcst, hnorm, hsp, hBor⟩
  have hExt : GlobalTheory.Published.SemiAbelianHomExtension := hGiven.2.2.1
  have hξ : IsCptGen Or.𝔐.ξ := Or.𝔐.tie.gen
  have hptz : Small.ptY Y zT = FinRd.Roots.gen T zV ≫ Or.𝔐.f :=
    GlobalTheory.T.root_origin_generic_frame_final E H Dw l Xo c O β Y SS RM Sys Fx Or Fr A p z ev hz hval hA la T io e y evT zT t hI' zV hR
  have hpty : Small.ptY Y y.1 = FinRd.Roots.gen T zV ≫ Or.𝔐.f := by
    rw [← hptz, Small.ptY, Small.ptY]
    congr 1
    apply Limits.pullback.hom_ext
    · rw [Small.ptF_fst, Small.ptF_fst, hBor.1]
    · rw [Small.ptF_snd, Small.ptF_snd]
  obtain ⟨G, t', m1, m2, ⟨ub, htan, heig, hbasis, hlift⟩, -⟩ := y.2.2
  obtain ⟨b, hb, hbact, hbu⟩ := GlobalTheory.T.frame_point_abelian_map_compat E H Dw l Xo c O β Y Or.𝔐.X Or.𝔐.t Or.𝔐.f Or.𝔐.m T.Fr y.1 t' m1 _ hpty
  obtain ⟨Ψ, hΨ, hm2, hΨact⟩ := GlobalTheory.T.complete_dvr_pullback_semiabelian E H hExt Or.𝔐.X Or.𝔐.t T zV G t' m2 b hb hbact
  have hsig : ∀ a, algebraMap T.V T.Fr (σ a) = io (embK c (Small.labelC s) a) := fun a => by
    rw [Small.embK_labelC]
    have h1 := hA.1 (labelEmb c s a)
    have h2 := hR ⟨_, h1⟩
    have h3 := LieTangent.valAt_base hξ (algebraMap T.V T.Fr) (hσ a)
    rw [← hcst _ h1]
    exact LieTangent.valAt_unique hξ h3 h2
  have hinj : Function.Injective (algebraMap T.V T.Fr) := IsFractionRing.injective _ _
  have hyb : ∀ i, ∃ w : EC, (MC.pt w).left = Spec.map (CommRingCat.ofHom (dualMap (algebraMap T.V T.Fr))) ≫
      (ub (Small.labelC s) (Small.labelFin Dw s i)).left ≫ Ψ := fun i =>
    GlobalTheory.T.tangent_vector_lie_model_lift E H Or.𝔐.X Or.𝔐.t T zV G Ψ hΨ EC MC _ (htan _ _)
  choose yb hyb using hyb
  have hybT : ∀ i, (MC.pt (yb i)).left ≫ Or.𝔐.m.φ = Small.tanY Y y.1 (Small.labelC s) (Small.labelFin Dw s i) := fun i => by
    obtain ⟨u', hu1, hu2⟩ := hlift (Small.labelC s) (Small.labelFin Dw s i)
    have hu2' : u' ≫ m2.φ = Spec.map (CommRingCat.ofHom (dualMap (algebraMap T.V T.Fr))) ≫
        (ub (Small.labelC s) (Small.labelFin Dw s i)).left := hu2
    have hbase : u' ≫ t'.G.hom = Spec.map (CommRingCat.ofHom (algebraMap T.Fr (DualNumber T.Fr))) :=
      base_eq T G t' m2 _ u' hu2'
    rw [← hbu _ _ u' hu1 hbase, hyb, ← hm2]
    simp only [Category.assoc]
    rw [← Category.assoc (Spec.map _), ← hu2']
    simp only [Category.assoc]
  have hr : labelRk Dw s = Dw.mult (Small.labelC s) := (Small.mult_labelC Dw s).symm
  have hu' : ∀ i, (MC.pt (u i)).left ≫ Or.𝔐.m.φ = Small.tanY Y zT (Small.labelC s) (Fin.cast hr i) := hu
  refine ⟨GlobalTheory.T.abelian_map_lie_model_eigen_frame E H Dw l Xo c O β Y Or.𝔐.X Or.𝔐.t Or.𝔐.f Or.𝔐.m T.Fr _ EC MC zT hptz _ _ hr u hu', yb,
    GlobalTheory.T.abelian_map_lie_model_lattice E H Dw l Xo c O β Y Or.𝔐.X Or.𝔐.t Or.𝔐.f Or.𝔐.m T.Fr _ EC MC zT hptz y.1 t hBor _ _ hr u yb hu' hybT, ?_⟩
  have hsm : AlgebraicGeometry.Smooth Or.𝔐.t.G.hom := Or.𝔐.t.semi.smooth
  refine GlobalTheory.T.eigen_lie_model_complete_dvr E H Or.𝔐.X Or.𝔐.t T zV G Ψ hΨ hΨact EC MC ρC hρ σ _ (fun i => ub (Small.labelC s) (Small.labelFin Dw s i))
    (fun i => htan _ _) (fun i a => heig _ _ a _ (hsig a)) ?_ yb hyb _ (fun w =>
      lieLat_fibAt_iff _ _ _ _ _ Or.𝔐.M T.V zV T.Fr EC MC hξ hsm (Or.𝔐.all _) (Or.𝔐.all _) w)
  intro w hw hwe
  have hw' : IsEigV c io G (Small.labelC s) w := fun a z' hz' => by
    have : z' = σ a := hinj (hz'.trans (hsig a).symm)
    rw [this]; exact hwe a
  obtain ⟨cf, hcf, -⟩ := hbasis _ w hw hw'
  exact ⟨_, isComb_cast hr _ _ _ hcf⟩
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.LieBasis
