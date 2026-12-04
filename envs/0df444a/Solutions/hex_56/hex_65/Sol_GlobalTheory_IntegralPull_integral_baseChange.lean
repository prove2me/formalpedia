-- Prove2me | solution 1 for GlobalTheory.IntegralPull.integral_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:43.420777+00:00
-- url     : https://prove2.me/submissions/1759e3b8-3445-4cb0-8bd6-7a240ae5d505

import Mathlib
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralGeneratorOfChartPointCdvr
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecUnitClosedFibre
import Definitions.hex_07.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelPadicPrincipallyPolarised
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_37.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GeneratesOfNonzeroOnSpecialFibre
import Theorems.hex_28.hex_3b.Thm_GlobalTheory_IntegralPull_generates_of_nonzero_on_special_fibre
import Theorems.hex_37.hex_2f.Thm_GlobalTheory_IntegralPull_tie_iff
import Theorems.hex_08.hex_87.Thm_GlobalTheory_IntegralPull_tie_pull
import Theorems.hex_d9.hex_e1.Thm_GlobalTheory_IntegralPull_sp_comp
import Theorems.hex_cd.hex_49.Thm_GlobalTheory_IntegralPull_dual_alg
import Theorems.hex_9f.hex_dd.Thm_GlobalTheory_IntegralPull_dual_comp
import Theorems.hex_50.hex_bc.Thm_GlobalTheory_IntegralPull_flat_of_injective
import Theorems.hex_04.hex_01.Thm_GlobalTheory_IntegralPull_isTan_iff_isTangent
import Theorems.hex_c9.hex_e3.Thm_GlobalTheory_IntegralPull_sec_cancel
import Theorems.hex_9f.hex_1a.Thm_GlobalTheory_IntegralPull_eigenbasis_baseChange
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_IntegralPull_exists_eigenvalue
import Theorems.hex_b3.hex_0f.Thm_GlobalTheory_IntegralPull_exists_nonzero_of_generator
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_04.hex_7a.Thm_GlobalTheory_CubeDescent_gs_appLE
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_94.hex_2b.Thm_GlobalTheory_FramedBaseChange_dual_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_8a.hex_0c.Thm_GlobalTheory_LinDescent_gs_appLE
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ef.hex_6d.Thm_GlobalTheory_ModFam_sec_cancel
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_ObjComp_sec_cancel
import Theorems.hex_96.hex_ce.Thm_GlobalTheory_ProjBaseChange_gs_appLE
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_Reg_ChartInhab_exists_comp_rig
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_aa.hex_be.Thm_GlobalTheory_SS_SpecialCount_sp_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_30.hex_30.Thm_GlobalTheory_SS_WeakNeronEx_sp_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a7.hex_d6.Thm_GlobalTheory_SegreCoord_gs_appLE
import Theorems.hex_51.hex_04.Thm_GlobalTheory_SemiPol_sp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.IntegralPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.IntegralPull
theorem _root_.solution (T T' : CDVR) (io : c.F →+* T.Fr) (io' : c.F →+* T'.Fr) (f : T.V →+* T'.V)
    (hf : Function.Injective f) :
    letI := io.toAlgebra
    letI := io'.toAlgebra
    ∀ (ψ : T.Fr →ₐ[c.F] T'.Fr), (∀ a, ψ (algebraMap T.V T.Fr a) = algebraMap T'.V T'.Fr (f a)) →
      ∀ (y : FrPt Xo c T.Fr) (y' : FrPt Xo c T'.Fr), FrMap ψ y y' → Integral T io y → Integral T' io' y' := by
  letI := io.toAlgebra
  letI := io'.toAlgebra
  intro ψ hψ y y' hm hy
  obtain ⟨L₁, L₂, -⟩ := GlobalTheory.firstFiveLaws
  obtain ⟨G, t, m1, m2, ⟨ub, h₁, h₂, h₃, h₄⟩, θ, hθ, w1, w2, σ, s1, θ2, a1, a2, a3, a4, a5, a6⟩ := hy
  obtain ⟨hx, hu, pm, hs, hb, ha⟩ := hm
  obtain ⟨G', ⟨m⟩⟩ : ∃ G' : SAB H (Sp T'.V), Nonempty (SABMap G' G (spMap f)) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (spMap f) G
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨t', ⟨n⟩⟩ : ∃ t' : SAB H (Sp T'.Fr), Nonempty (SABMap t' t (spMap ψ.toRingHom)) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (spMap ψ.toRingHom) t
    exact ⟨_, ⟨m⟩⟩
  have hι : ψ.toRingHom.comp (algebraMap T.V T.Fr) = (algebraMap T'.V T'.Fr).comp f := RingHom.ext hψ
  have hio : spMap (algebraMap T'.V T'.Fr) ≫ spMap f = spMap ψ.toRingHom ≫ spMap (algebraMap T.V T.Fr) := by
    rw [← sp_comp, ← sp_comp, hι]
  obtain ⟨w0, r0⟩ := exists_rigIso n
  obtain ⟨m1', e₁, -⟩ := exists_comp_rig m1 n y'.x hx a1 r0
  obtain ⟨m2', e₂, -⟩ := exists_comp_rig m2 n _ hio a2 r0
  have T₀ := (tie_iff m1 m2 θ y.s).1 ⟨w1, w2, σ, s1, θ2, a1, a2, a3, a4, a5, a6⟩
  have T₁ := tie_pull m1 m2 θ y.s n m1' m2' hx hio e₁ e₂ y'.s pm hs hb (fun Z r z j hz => by
    have hle := FramedBaseChange.chart_le pm hs (fun _ => j)
    rw [← ha _ hle, gs_appLE pm _ _ hle r z hz]) T₀
  obtain ⟨w1', w2', σ', s1', θ2', r1, r2, i1, i2, p2, hg⟩ := (tie_iff m1' m2' θ y'.s).2 T₁
  obtain ⟨m', e₃⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ m m2'
  obtain ⟨θ', w', hnz, r', i'⟩ := sec_cancel m m' m2' rfl e₃ θ w2' σ' θ2' r2 i2 p2
  choose ρ hρ using exists_eigenvalue (c := c) T io
  have eig : ∀ (T : CDVR) (io : c.F →+* T.Fr) (G : SAB H (Sp T.V)) (τ : E →+* ℂ) (ρ : 𝓞 E → T.V),
      (∀ x, algebraMap T.V T.Fr (ρ x) = io (embK c τ x)) → ∀ w : epsR T.V ⟶ G.G,
      IsEigV c io G τ w ↔ ∀ x : 𝓞 E, (w ≫ G.act.act x).left = spMap (epsScaleR (ρ x)) ≫ w.left :=
    fun T io G τ ρ hρ w => ⟨fun h x => h x _ (hρ x), fun h x s hs => by
      obtain rfl : s = ρ x := IsFractionRing.injective T.V T.Fr (hs.trans (hρ x).symm)
      exact h x⟩
  have hρ' : ∀ τ x, algebraMap T'.V T'.Fr (f (ρ τ x)) = io' (embK c τ x) := fun τ x => by
    rw [← hψ, hρ]
    exact ψ.commutes _
  choose u k₁ k₂ k₃ k₄ using fun τ => eigenbasis_baseChange f (flat_of_injective f hf) G G' m (ρ τ) (ub τ)
    (fun k => (isTan_iff_isTangent _).1 (h₁ τ k)) (fun k => (eig T io G τ _ (hρ τ) _).1 (h₂ τ k))
    (fun w hw he => h₃ τ w ((isTan_iff_isTangent _).2 hw) ((eig T io G τ _ (hρ τ) _).2 he))
  refine ⟨G', t', m1', m', ⟨u, fun τ i => (isTan_iff_isTangent _).2 (k₂ τ i), fun τ i => (eig T' io' G' τ _ (hρ' τ) _).2 (k₃ τ i),
    fun τ w h1 h2 => k₄ τ w ((isTan_iff_isTangent _).1 h1) ((eig T' io' G' τ _ (hρ' τ) w).1 h2), fun τ i => ?_⟩, θ',
    generates_of_nonzero_on_special_fibre L₁ L₂ E H Dw l Xo c T' G' t' y'.x m1' m' θ'
      (hnz _ (exists_nonzero_of_generator T G t m1 m2 θ hθ _)),
    w1', w', σ', s1', thfPull G'.PP.L m'.φ θ', r1, r', i1, i', fun _ _ => rfl, hg⟩
  obtain ⟨q, q1, q2⟩ := h₄ τ i
  have ub₀ : (ub τ i).left ≫ G.G.hom = spMap (algebraMap T.V (DualNumber T.V)) := Over.w (ub τ i)
  have ub₁ : (u τ i).left ≫ G'.G.hom = spMap (algebraMap T'.V (DualNumber T'.V)) := Over.w (u τ i)
  have hpre : IsPreimmersion (spMap (algebraMap T.V T.Fr)) := IsPreimmersion.of_isLocalization (nonZeroDivisors T.V)
  have qb : q ≫ t.G.hom = spMap (algebraMap T.Fr (DualNumber T.Fr)) := by
    rw [← cancel_mono (spMap (algebraMap T.V T.Fr)), Category.assoc, ← m2.cart.1.w, ← Category.assoc, q2,
      Category.assoc, ub₀, dual_alg]
  have cnd : (spMap (dualMap ψ.toRingHom) ≫ q) ≫ t.G.hom =
      spMap (algebraMap T'.Fr (DualNumber T'.Fr)) ≫ spMap ψ.toRingHom := by
    rw [Category.assoc, qb, dual_alg]
  have p1 := n.cart.1.lift_fst _ _ cnd
  have p2 := n.cart.1.lift_snd _ _ cnd
  refine ⟨n.cart.1.lift _ _ cnd, ?_, ?_⟩
  · rw [e₁, ← Category.assoc, p1, Category.assoc, q1, hu]
  · apply m.cart.1.hom_ext
    · rw [Category.assoc, Category.assoc, k₁, ← e₃, e₂, ← Category.assoc, p1, Category.assoc, q2, ← Category.assoc,
        ← Category.assoc, ← dual_comp, ← dual_comp, hι]
    · rw [Category.assoc, Category.assoc, m'.cart.1.w, ← Category.assoc, p2, ub₁, dual_alg]
end GlobalTheory.IntegralPull
