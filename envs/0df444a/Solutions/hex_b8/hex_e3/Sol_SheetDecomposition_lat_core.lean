-- Prove2me | solution 1 for SheetDecomposition.lat_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:38.921842+00:00
-- url     : https://prove2.me/submissions/4dc39654-386c-4883-8653-2b39fb3298b2

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_8c.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparison
import Definitions.hex_27.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsCompatibleGeneric
import Definitions.hex_db.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstantsGenericPointStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDominantHodgeStatement
import Definitions.hex_dd.hex_90.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushLat
import Theorems.hex_34.hex_e8.Thm_SheetDecomposition_cst_eq
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_03.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_finrank_eigSp_baseChange
import Theorems.hex_c7.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptStalk_eigLat_eq_pull
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptStalk_isIntegrallyClosed_regAt
import Theorems.hex_44.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptStalk_main
import Theorems.hex_85.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptStalk_map_act
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptStalk_map_mem_eigSp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_99.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_LieMove_main
import Theorems.hex_96.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LieProj_lie_finite_projective_baseChange
import Theorems.hex_40.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_main
import Theorems.hex_4b.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_semilin
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_bf.hex_5d.Thm_UpperTheory_Reformulated_B_Ydc3_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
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



set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.CptStalk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {Ω₀ : Type} [Field Ω₀] {ξ₀ : Sp Ω₀ ⟶ Y.X} {Li₀ : Type}
  [AddCommGroup Li₀] [Module Ω₀ Li₀] (M₀ : LieModel Y.t.G ξ₀ Li₀) (ρ₀ : 𝓞 E →+* Module.End Ω₀ Li₀) (cst₀ : c.F →+* Ω₀)
  (b : ∀ s, Fin (labelRk D s) → Li₀)
variable {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace SheetDecomposition
theorem _root_.solution (𝔐 : HodgeCpt Y S y) (ψ : Ω₀ →+* Ω) (j : Li₀ →+ 𝔐.Li) (hg : IsCptGen ξ₀)
    (hd : GlobalTheory.CompanionTheory.Ar.Dominates 𝔐.ξ ξ₀ 𝔐.f ψ) (hs : ξ₀ ≫ Y.s = spMap (cst₀.comp (algebraMap (𝓞 c.F) c.F)))
    (hact : M₀.IsActOf Y.t.act.act ρ₀)
    (hj : ∀ e, (𝔐.M.pt (j e)).left ≫ 𝔐.m.φ = spMap (dualMap ψ) ≫ (M₀.pt e).left)
    (hb : ∀ s, LinearIndependent Ω₀ (b s) ∧ Submodule.span Ω₀ (Set.range (b s)) = eigSp ρ₀ (cst₀.comp (labelEmb c s))) :
    (∀ s, LinearIndependent Ω (fun m => j (b s m)) ∧ Submodule.span Ω (Set.range fun m => j (b s m)) = 𝔐.Vgen s) ∧
      ∀ q : Cpt 𝔐.ξ, (∀ p : ℕ, p.Prime → ¬ InFibre 𝔐.ξ p q) → ∀ s, 𝔐.V s q = Submodule.span (regAt 𝔐.ξ q)
        {w | ∃ a ∈ coordSet M₀ ρ₀ cst₀ b s (𝔐.f q.1), w = ∑ m, ψ (a m) • j (b s m)} := by
  have hcst : ψ.comp cst₀ = 𝔐.cst := cst_eq (cst₀ := cst₀) 𝔐 ψ hd hs
  haveI : CharZero Ω₀ := (RingHom.charZero_iff cst₀.injective).mp inferInstance
  haveI : CharZero Ω := (RingHom.charZero_iff 𝔐.cst.injective).mp inferInstance
  have hsemi : ∀ (a : Ω₀) (e : Li₀), j (a • e) = ψ a • j e := LiePull.semilin 𝔐.m.cart hj
  refine ⟨fun s => ?_, fun q hq s => ?_⟩
  · have hsm : Smooth Y.t.G.hom := Y.t.semi.smooth
    have hsm' : Smooth 𝔐.t.G.hom := 𝔐.t.semi.smooth
    obtain ⟨hext, htop, -⟩ := LiePull.main _ _ _ _ ξ₀ 𝔐.ξ 𝔐.f ψ Y.t.G 𝔐.t.G 𝔐.m.φ _ _ M₀ 𝔐.M j hg
      𝔐.tie.gen hd 𝔐.m.cart hsm hj
    have hli : LinearIndependent Ω (fun m => j (b s m)) := hext.2 _ (b s) (hb s).1
    refine ⟨hli, ?_⟩
    have hle : Submodule.span Ω (Set.range fun m => j (b s m)) ≤ 𝔐.Vgen s := by
      rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      have hm : b s m ∈ eigSp ρ₀ (cst₀.comp (labelEmb c s)) := (hb s).2 ▸ Submodule.subset_span ⟨m, rfl⟩
      have h1 := map_mem_eigSp 𝔐.m hact 𝔐.act hj hsemi _ hm
      rw [← RingHom.comp_assoc, hcst] at h1
      exact h1
    haveI : Module.Finite Ω₀ Li₀ := (LieProj.lie_finite_projective_baseChange _ _ _ _ _ M₀).1
    haveI : Module.Finite Ω 𝔐.Li := (LieProj.lie_finite_projective_baseChange _ _ _ _ _ 𝔐.M).1
    letI : Algebra Ω₀ Ω := ψ.toAlgebra
    have hsemi' : ∀ (a : Ω₀) (e : Li₀), j (a • e) = (algebraMap Ω₀ Ω) a • j e := hsemi
    let B := Module.finBasis Ω₀ Li₀
    have hBspan : Submodule.span Ω (Set.range fun k => j (B k)) = ⊤ := by
      rw [eq_top_iff, ← htop, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      rw [← B.sum_repr e, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [hsemi]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hfr := EigRank.finrank_eigSp_baseChange Ω₀ Ω (𝓞 E) Li₀ 𝔐.Li _ B j hsemi'
      (hext.2 _ B B.linearIndependent) hBspan ρ₀ 𝔐.ρ
      (fun a e => (map_act 𝔐.m hact 𝔐.act hj a e).symm) (cst₀.comp (labelEmb c s))
    have h0 : Module.finrank Ω₀ (eigSp ρ₀ (cst₀.comp (labelEmb c s))) = labelRk D s := by
      rw [← (hb s).2, finrank_span_eq_card (hb s).1, Fintype.card_fin]
    have h2 : (algebraMap Ω₀ Ω).comp (cst₀.comp (labelEmb c s)) = 𝔐.cst.comp (labelEmb c s) := by
      rw [RingHom.algebraMap_toAlgebra, ← RingHom.comp_assoc, hcst]
    rw [h2, h0] at hfr
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, Fintype.card_fin, hfr]
    rfl
  · have hnot : ¬ ∃ p ∈ S, InFibre 𝔐.ξ p q := fun ⟨p, hp, hf⟩ => hq p (𝔐.S_prime p hp) hf
    have hV : 𝔐.V s q = 𝔐.M.eigLat 𝔐.ρ ((ψ.comp cst₀).comp (labelEmb c s)) q := by
      simp only [HodgeCpt.V, Lat.patch, if_neg hnot, HodgeCpt.dR, HodgeCpt.emb, hcst]
    rw [hV, eigLat_eq_pull c 𝔐.m cst₀ hg 𝔐.tie.gen hd hact 𝔐.act (isIntegrallyClosed_regAt Y.normal hg)
      (isIntegrallyClosed_regAt 𝔐.normal 𝔐.tie.gen) hj s q hq]
    simp only [Lat.pull]
    congr 1
    ext w
    simp only [Set.mem_setOf_eq, coordSet]
    constructor
    · rintro ⟨h, e, he, rfl⟩
      have he' : e ∈ eigSp ρ₀ (cst₀.comp (labelEmb c s)) := by
        simp only [LieModel.eigLat, Lat.inter] at he
        exact (Submodule.mem_inf.1 he).2
      rw [← (hb s).2, Submodule.mem_span_range_iff_exists_fun] at he'
      obtain ⟨a, rfl⟩ := he'
      refine ⟨a, ⟨h, he⟩, ?_⟩
      simp only [map_sum, hsemi]
    · rintro ⟨a, ⟨h, ha⟩, rfl⟩
      refine ⟨h, _, ha, ?_⟩
      simp only [map_sum, hsemi]
end SheetDecomposition
