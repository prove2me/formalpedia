-- Prove2me | solution 2 for GlobalTheory.EigenGerm.eigen_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:35.605702+00:00
-- url     : https://prove2.me/submissions/1b4bf42e-676e-4a5d-ad91-34874111e286

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Definitions.hex_a5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterEqWeilPairing
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGeStatement
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPointStatement
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLiftPointTranslationFieldPointStatement
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EigenEquationTranslationKernelGenericFibreStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivativeCongruenceGermIntegralTranslate
import Theorems.hex_cd.hex_84.Thm_GlobalTheory_EigenGerm_gs_comp_eq_constVal
import Theorems.hex_01.hex_b7.Thm_GlobalTheory_EigenGerm_dof_of_tangent
import Theorems.hex_17.hex_12.Thm_GlobalTheory_EigenGerm_comp_map_eq_one
import Theorems.hex_8c.hex_88.Thm_GlobalTheory_EigenGerm_gs_div_mul
import Theorems.hex_f2.hex_1a.Thm_GlobalTheory_EigenGerm_solve_germ
import Theorems.hex_52.hex_c7.Thm_GlobalTheory_EigenGerm_eigen_at_field_points
import Theorems.hex_54.hex_0b.Thm_GlobalTheory_EigenGerm_coeff_dof_sub_mem
import Theorems.hex_c3.hex_6f.Thm_GlobalTheory_EigenGerm_exists_evHom
import Theorems.hex_a1.hex_06.Thm_GlobalTheory_EigenGerm_isSer1_mul_pow
import Theorems.hex_3f.hex_b9.Thm_GlobalTheory_EigenGerm_isSer1_res
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_97.hex_c7.Thm_GlobalTheory_FamGerm_Pt1_exists_frameSer
import Theorems.hex_91.hex_4a.Thm_GlobalTheory_FamGerm_surjective_appTop_sq_cube
import Theorems.hex_c9.hex_ed.Thm_GlobalTheory_FrameGeo_IsExpOf_mul
import Theorems.hex_80.hex_17.Thm_GlobalTheory_FrameGeo_frame_pullback_geo
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_da.hex_42.Thm_GlobalTheory_GermExist_isUnit_of_isSer1
import Theorems.hex_f4.hex_8f.Thm_GlobalTheory_GermExist_top_le_preimage_wchart
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_16.hex_b1.Thm_GlobalTheory_JetSer_FBOf_exists_good_const
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_34.hex_83.Thm_GlobalTheory_PullExpField_hom_TF
import Theorems.hex_72.hex_72.Thm_GlobalTheory_PullGerm_exists_evHom
import Theorems.hex_93.hex_88.Thm_GlobalTheory_PullGerm_exists_norm
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_PullGerm_surjective_appTop
import Theorems.hex_f5.hex_2e.Thm_GlobalTheory_PullLin_pullAl_smul
import Theorems.hex_c2.hex_4c.Thm_GlobalTheory_T_exists_integralExpansions_of_valuation_ge
import Theorems.hex_7a.hex_4b.Thm_GlobalTheory_T_fn_eigen_equation_of_forall_geometric_point_alt
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_27.hex_91.Thm_GlobalTheory_character_eq_weil_pairing
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_f0.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_26.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_H1_pow_eq_one_of_kill
import Theorems.hex_5e.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_single_point_zero_constant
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB FGLaw ev pt Dof)
open GlobalTheory.FieldBaseChange (constVal constVal_specMap gs_scal)
open GlobalTheory.JetSer (fnVal IsSer1)
namespace GlobalTheory.EigenGerm
theorem _root_.solution : Laws → Laws4 → TwistBCSpanStatement → JetSer.JetAlgSt → JetSer.RepSt → JetSer.SerSt →
    JetSer.SerExSt → JetSer.RosIdSt → JetSer.ChartBCSt → FamGerm.GermExSt → EigGermSt := by
  intro hL _ _ hJet hRep hSer hEx hRos _ hGerm E _ _ _ H V _ _ _ F _ _ _ _ _ _ y a p k hp hk ha Λ e yy α hα he
    ⟨κ, Z, jZ, kZ, hκ, hfin, hflat, hred, hjZ, hja, hval, htan⟩ Dw I hco ⟨u₁, u₂, huu⟩
  let _ := H.starRing
  have := y.P.U.smooth
  have := y.t.act.hom a
  have hLB := y.P.U.LG.isLB
  have hk₁ : 1 ≤ k := by omega
  have hq : 1 ≤ k * p := Nat.mul_pos hk₁ hp.pos
  obtain ⟨b, hb, hW⟩ := character_eq_weil_pairing E H V F y.P.A y.P.oA Dw I p k hp.pos hk₁ hco a u₁ u₂ ha huu κ hκ
  obtain ⟨fT, h₁, h₂, -⟩ := y.tors F (k * p) hq
  obtain ⟨pt, hpt⟩ := h₂ b (by rw [pow_mul', pow_eq_one_of_kill y.P.oA.toRingAct ha b hb, one_pow])
  have hTo := (h₁ pt b).2 hpt.symm
  refine ⟨pt, b, hTo, hb, fun w hw s s' t' c hP hΦ hV h ω hh hω f hf l mo => ?_⟩
  obtain ⟨s₂, s₃⟩ := surjective_appTop_sq_cube y.P.U.toUnifPre
  obtain ⟨⟨mu₀, hmu₀⟩, hgeo⟩ := FrameGeo.frame_pullback_geo hJet hRep hSer hEx hRos V y.t.G
    (PullGerm.surjective_appTop s₂) s₂ s₃ y.P.U.LG y.P.U.cubG (𝓞 E) y.t.act y.u y.hu y.d y.x y.hx y.j y.hj y.B y.hB
    H.w0 y.ρ y.hρ a p ha
  obtain ⟨mu, hmu, hn⟩ := PullGerm.exists_norm y.P.U.LG (y.t.act.act a) hp.pos mu₀ hmu₀
  obtain ⟨r, hr⟩ := y.exists_frameSer
  let U : y.t.G.left.Opens := LB.wchart y.P.U.LG.L ![𝟙 y.t.G.left, (y.t.act.act a).left] (fun _ => y.j)
  have hU : ⊤ ≤ η[y.t.G].left ⁻¹ᵁ U := by
    refine GermExist.top_le_preimage_wchart _ _ _ _ fun i => ?_
    have key : η[y.t.G].left ≫ (![𝟙 y.t.G.left, (y.t.act.act a).left] : Fin 2 → _) i = η[y.t.G].left := by
      fin_cases i
      · exact Category.comp_id _
      · show η[y.t.G].left ≫ (y.t.act.act a).left = _
        rw [← Over.comp_left, IsMonHom.one_hom]
    rw [key]; exact y.hj
  have hle : U ≤ LB.wchart y.P.U.LG.L (fun _ : Fin 1 => 𝟙 y.t.G.left) (fun _ => y.j) :=
    fun x hx => Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hx 0
  have ser := fun g => ((hEx V y.t.G y.d y.x y.hx).1 U hU g).exists
  obtain ⟨M, hM⟩ := ser (mu.s (fun _ => y.j)).val
  obtain ⟨w₁, κ₁, hw₁, hexp⟩ := hgeo mu hmu M r hM hr
  obtain ⟨r', hr'⟩ := (GermExist.isUnit_of_isSer1 hRep hSer y.hx (Units.isUnit _) hr).exists_right_inv
  have hMu := GermExist.isUnit_of_isSer1 hRep hSer y.hx (Units.isUnit _) hM
  obtain ⟨n, cc, σ, fi, hcc, hσ, hlin⟩ := GlobalTheory.T.exists_integralExpansions_of_valuation_ge hL V y.ϖ y.hϖ y.P.D y.P.A y.t.G y.P.U y.Q y.hQ F y.v y.hv
    (k * p) hq (c • t') 0 hV
  let cO : Fin n → TWO.Ov y.v := fun i => ⟨cc i, hcc i⟩
  obtain ⟨m, hm⟩ : ∃ m : Γ(y.t.G.left, U)ˣ, m = mu.s (fun _ => y.j) := ⟨_, rfl⟩
  obtain ⟨sl, hsl⟩ : ∃ sl : Fin n → Γ(y.t.G.left, U), ∀ i, sl i * m.val ^ k =
      (y.t.G.left.presheaf.map (homOfLE hle).op).hom ((σ i).f (fun _ => y.j)) :=
    ⟨fun i => (y.t.G.left.presheaf.map (homOfLE hle).op).hom ((σ i).f (fun _ => y.j)) * (m⁻¹).val ^ k, fun i => by
      rw [_root_.mul_assoc, ← mul_pow, Units.inv_mul, one_pow, _root_.mul_one]⟩
  choose S hS using fun i => ser (sl i)
  have hS' : ∀ i, IsSer1 y.x _ ((σ i).f (fun _ => y.j)) (S i * M ^ k) := fun i => by
    refine isSer1_res hle ?_
    rw [← hsl i]
    exact isSer1_mul_pow hJet (hS i) (by rw [hm]; exact hM) k
  obtain ⟨gm₀, hgm⟩ := hGerm E H V F y (k * p) hq
  have hfe := ((hgm _ _).1 hf).trans ((hgm _ _).1 ⟨n, cc, σ, fi, fun i => S i * (M ^ k * r' ^ (k * p)), r, hσ, hlin,
    hr, fun i => ⟨_, hS' i, by
      rw [_root_.mul_assoc, _root_.mul_assoc, ← mul_pow, _root_.mul_comm r', hr', one_pow, _root_.mul_one]⟩, rfl⟩).symm
  obtain ⟨Φ, hΦ'⟩ := phiFun_of hL V (maximalIdeal V) y.P.D F (k * p) hq pt w hw
  have hΦc : PhiRel y.P.D.toPre F (k * p) pt w (c • s') (c • t') :=
    (hΦ' _ _).2 (by rw [(hΦ' _ _).1 hΦ, map_smul])
  have hall := GlobalTheory.T.fn_eigen_equation_of_forall_geometric_point_alt V (TWO.Ov y.v) F Subtype.val_injective (TWO.fO y.v y.hϖ y.hv) y.t.G inferInstance Z hfin
    hflat hred jZ hjZ U n cO sl kZ (fun T e c₀ r g hg z hz hz' => by
      have w₀ : (c₀.left ≫ jZ) ≫ y.t.G.hom = jFK (R := V) F ≫ jK V := by
        have a₁ : c₀.left ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap (TWO.Ov y.v) F)) := Over.w c₀
        rw [Category.assoc, hjZ, ← Category.assoc, a₁, PullExpField.hom_TF, ← Spec.map_comp]
        rfl
      let x₀ : TFK (R := V) F ⟶ (Over.pullback (jK V)).obj y.t.G :=
        Over.homMk (pullback.lift (c₀.left ≫ jZ) (jFK (R := V) F) w₀) (pullback.lift_snd _ _ _)
      have hx₀ : x₀.left ≫ pullback.fst y.t.G.hom (jK V) = c₀.left ≫ jZ := pullback.lift_fst _ _ _
      have hx₁ : ((x₀ ≫ y.P.U.gen.hom) ≫ y.P.U.gen.inv).left ≫ pullback.fst y.t.G.hom (jK V) = c₀.left ≫ jZ := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, hx₀]
      have hkill : (x₀ ≫ y.P.U.gen.hom) ≫ y.P.oA.act a = 1 := by
        have := y.P.U.gen_hom
        have e₂ : (Over.pullback (jK V)).map (y.t.act.act a) ≫ y.P.U.gen.hom = y.P.U.gen.hom ≫ y.P.oA.act a :=
          y.P.lin.ext a
        rw [Category.assoc, ← e₂, ← Category.assoc, comp_map_eq_one (jK V) _ x₀
          (by rw [hx₀, Category.assoc, Category.assoc, hja]), MonObj.one_comp]
      obtain ⟨J, hJ, hJ'⟩ := JetSer.FBOf.exists_good_const _ hLB y.j z
      have key := eigen_at_field_points hL y.P F a hp.pos hk ha mu hmu hn pt b hTo w hw (c • s) (c • s') (c • t')
        (PullLin.pullAl_smul _ a k p c hP) hΦc cc σ fi hσ hlin _ _ hkill (hW _ hkill) T e r g
        (by rw [hx₁, hg, Category.assoc]) z J hJ
      simp only [fun i => gs_div_mul _ k y.j mu (σ i) hle m hm _ (hsl i) _ z hz hJ',
        fun i => gs_div_mul _ k y.j mu (σ i) hle m hm _ (hsl i) _ z hz' hJ',
        ← _root_.mul_assoc, ← Finset.sum_mul] at key
      rw [gs_comp_eq_constVal e c₀.left ⊤ le_top, hval c₀ _ hx₁]
      refine (((val mu (r * g).left z J).isUnit.pow k).mul ((val mu r.left z J).isUnit.pow k)).mul_right_cancel ?_
      refine (_root_.mul_assoc _ _ _).symm.trans (key.trans ?_)
      exact (mul_right_comm _ _ _).trans (_root_.mul_assoc _ _ _))
  obtain ⟨wt, φ, hφ, hwφ, hwk⟩ := htan l
  have hD := dof_of_tangent hJet hRep hSer (TWO.fO y.v y.hϖ y.hv) _ y.hx y.B.G y.hB.law hU sl S hS cO jZ hjZ kZ hall
    (e l) (yy l) wt φ hφ hwφ hwk
  have eV : TWO.algVF (V := V) (F := F) = algebraMap V F := (IsScalarTower.algebraMap_eq V _ F).symm
  have hβ : (algebraMap (TWO.Ov y.v) F).comp (TWO.fO y.v y.hϖ y.hv) = algebraMap V F := eV
  obtain ⟨Ψ, hΨ⟩ := exists_evHom (a := ![y.B.A.act a]) (TB.WickVanishing.single_point_zero_constant (y.B.A.const a))
  obtain ⟨x, hx, hxe⟩ := coeff_dof_sub_mem (TWO.fO y.v y.hϖ y.hv) (algebraMap (TWO.Ov y.v) F) Subtype.val_injective hβ
    _ y.B a (e l) (α l) (yy l) (hα l) (he l) _ hD r' ((κ₁⁻¹ ^ k : Vˣ) : V) k f (by
      rw [Units.val_pow_eq_pow_val, map_pow, map_pow]
      refine solve_germ (W := FB.toK F ω) (R := FB.toK F r) (R' := FB.toK F r') (M := FB.toK F M)
        (K := MvPowerSeries.C (algebraMap V F κ₁)) (E := FB.toK F (ev (n := 1) ![y.B.A.act a] r)) (p := p)
        (hMu.map _) ?_ ?_ ?_ ?_ ?_
      · rw [hω, ← hexp F h hh, ← map_pow, ← map_mul, hw₁, map_mul, map_mul, MvPowerSeries.map_C]
      · rw [← map_mul, hr', map_one]
      · rw [← map_mul, hΨ, hΨ, ← map_mul, hr', map_one, map_one]
      · rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
      · rw [hfe, map_sum, Finset.sum_mul, eV]
        refine Finset.sum_congr rfl fun i _ => ?_
        have mm : MvPowerSeries.map (algebraMap (TWO.Ov y.v) F) (MvPowerSeries.map (TWO.fO y.v y.hϖ y.hv) (S i)) =
            MvPowerSeries.map (algebraMap V F) (S i) := by
          rw [← hβ]; rfl
        rw [map_mul, map_mul, map_pow, map_pow, map_mul, MvPowerSeries.map_C, mm, _root_.mul_assoc]
        rfl) mo
  obtain ⟨x', rfl⟩ := Ideal.mem_span_singleton'.1 hx
  refine le_of_le_of_eq ?_ (congrArg y.v hxe).symm
  rw [map_mul, map_natCast (algebraMap (TWO.Ov y.v) F), AddValuation.map_mul]
  exact le_add_of_nonneg_left (TWO.v_nonneg y.v x')
end GlobalTheory.EigenGerm
