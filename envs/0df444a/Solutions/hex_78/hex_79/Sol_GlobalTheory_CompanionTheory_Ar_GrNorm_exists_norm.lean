-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GrNorm.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:03:27.721061+00:00
-- url     : https://prove2.me/submissions/74ebc324-cf43-4034-a2ca-9617c1235b17

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_3f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeHermitianFormExistsStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_1c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPointStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Theorems.hex_59.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_scale_frame
import Theorems.hex_6d.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_core
import Theorems.hex_1d.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_not_inFibre
import Theorems.hex_75.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_exists_dual
import Theorems.hex_88.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_interior_pol
import Theorems.hex_d0.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_tan_of_valAt
import Theorems.hex_96.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_exists_sub_mem_flagStep
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_c0.hex_ab.Thm_GlobalTheory_AnalyticHom_val_zero
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_d7.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_FlagGrGen_gr_isGenAt
import Theorems.hex_a3.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_one
import Theorems.hex_38.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_zero
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_95.hex_9f.Thm_GlobalTheory_Published_SemiAbelianHomExtension_generic
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_e9.hex_9b.Thm_GlobalTheory_SplitTorus_val_zero
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_38.hex_f6.Thm_GlobalTheory_T_hodge_cpt_away_from_primes
import Theorems.hex_8a.hex_17.Thm_GlobalTheory_T_hodge_cpt_interior_generic
import Theorems.hex_17.hex_86.Thm_GlobalTheory_T_hodge_hermitian_form_exists
import Theorems.hex_99.hex_39.Thm_GlobalTheory_T_lattice_regular_at_local_point
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_T_lie_lattice_eval_at_local_ring
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d9.hex_20.Thm_GlobalTheory_ZH_RatModel_val_zero
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GrNorm
open scoped ComplexOrder Matrix
namespace GlobalTheory.CompanionTheory.Ar.GrNorm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag), Function.Injective β → ∀ (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X), 𝔐.Interior z → ∀ s (i : Fin (labelRk D s)) (t : Ω), ((𝔐.V s).gr (Fl.b s) i).IsGenAt ⟨centre z, 𝔐.all _⟩ t → ∃ ν : ℝ, 0 < ν ∧ ∀ (t' : Ω) (ν' : ℝ), 𝔐.M.IsGrNorm 𝔐.t.PP.L (𝔐.V s) (Fl.b s) i z t' ν' ↔ ∃ u : ℂ, u ≠ 0 ∧ ValAt 𝔐.ξ z (t' / t) u ∧ ν' = ‖u‖ * ν := by
  intro E _ _ _ H D l Xo c O _ β Y S Ω _ K _ J _ y 𝔐 Fl hβ z hz s i t ht
  classical
  have hgen : genPt 𝔐.ξ ⤳ centre z := 𝔐.all _
  have hξ : IsCptGen 𝔐.ξ := 𝔐.tie.gen
  set q : Cpt 𝔐.ξ := ⟨centre z, hgen⟩ with hq
  obtain ⟨-, -, -, -, -, -, hind, -⟩ := GlobalTheory.T.hodge_cpt_interior_generic E H D l Xo c O β Y S Ω K J y 𝔐 hβ
  obtain ⟨hV, -, hlat⟩ := GlobalTheory.T.hodge_cpt_away_from_primes E H D l Xo c O β Y S Ω K J y 𝔐 hβ q fun r hr => not_inFibre hξ hgen hr
  have hsm : Smooth 𝔐.t.G.hom := 𝔐.t.semi.smooth
  obtain ⟨Vz, _, _, ⟨MR⟩⟩ := lieModel_exists 𝔐.X 𝔐.t.G ℂ z
  obtain ⟨ev, hev1, hev2, -⟩ := GlobalTheory.T.lie_lattice_eval_at_local_ring 𝔐.X 𝔐.t.G Ω 𝔐.ξ 𝔐.Li 𝔐.M ℂ z hgen Vz MR hξ hsm
  obtain ⟨h, hHI, hh, hp⟩ := GlobalTheory.T.hodge_hermitian_form_exists E H 𝔐.X 𝔐.t z Vz MR (interior_pol 𝔐 hβ z hz)

  let eA : 𝔐.X.presheaf.stalk q.1 ≃+* regAt 𝔐.ξ q :=
    RingEquiv.ofBijective (genMap 𝔐.ξ q).rangeRestrict ⟨fun a b e => hξ.inj q (congrArg Subtype.val e),
      (genMap 𝔐.ξ q).rangeRestrict_surjective⟩
  let φ : regAt 𝔐.ξ q →+* ℂ := (Scheme.stalkClosedPointTo z).hom.comp (eA.symm : regAt 𝔐.ξ q →+* 𝔐.X.presheaf.stalk q.1)
  have hφ : ∀ a : regAt 𝔐.ξ q, ValAt 𝔐.ξ z (a : Ω) (φ a) := fun a =>
    ⟨hgen, eA.symm a, congrArg Subtype.val (eA.apply_symm_apply a), rfl⟩
  have hloc : ∀ a : regAt 𝔐.ξ q, φ a ≠ 0 → IsUnit a := fun a ha => by
    have := CxVal.isUnit (z := z) (eA.symm a) ha
    simpa using this.map eA

  let val : 𝔐.Li → Vz := fun e => if he : e ∈ 𝔐.M.lat q then ev ⟨e, he⟩ else 0
  have hval : ∀ e (he : e ∈ 𝔐.M.lat q), val e = ev ⟨e, he⟩ := fun e he => dif_pos he
  have h0 : val 0 = 0 := by
    rw [hval 0 (zero_mem _)]
    exact map_zero ev
  have hadd : ∀ e ∈ 𝔐.M.lat q, ∀ e' ∈ 𝔐.M.lat q, val (e + e') = val e + val e' := fun e he e' he' => by
    rw [hval _ (add_mem he he'), hval e he, hval e' he']
    exact map_add ev ⟨e, he⟩ ⟨e', he'⟩
  have hsmul : ∀ a : regAt 𝔐.ξ q, ∀ e ∈ 𝔐.M.lat q, val ((a : Ω) • e) = φ a • val e := fun a e he => by
    have hm : (a : Ω) • e ∈ 𝔐.M.lat q := (𝔐.M.lat q).smul_mem a he
    rw [hval _ hm, hval e he]
    exact hev2 a (φ a) ⟨e, he⟩ (hφ a)
  have hvalAt : ∀ e (he : e ∈ 𝔐.M.lat q), 𝔐.M.ValAt z e (MR.pt (val e)) := fun e he =>
    (hev1 e _).2 ⟨he, (hval e he).symm⟩

  have hVL : 𝔐.V s q ≤ 𝔐.M.lat q := by
    rw [hV s, hlat]
    exact le_iSup (fun s' => 𝔐.dR s' q) s

  have hfr : ∀ b : Fin (labelRk D s) → 𝔐.Li, LinearIndependent Ω b →
      𝔐.V s q = Submodule.span (regAt 𝔐.ξ q) (Set.range b) → LinearIndependent ℂ fun k => val (b k) := by
    intro b hb hVb
    obtain ⟨π, hπ, hreg⟩ := exists_dual 𝔐 hind q hlat s b hb ((hV s).symm.trans hVb)
    have hbL : ∀ k, b k ∈ 𝔐.M.lat q := fun k => hVL (hVb ▸ Submodule.subset_span ⟨k, rfl⟩)
    have hg : ∀ j, ∃ g : Vz →ₗ[ℂ] ℂ, ∀ k, g (val (b k)) = if j = k then 1 else 0 := fun j => by
      obtain ⟨g, hg⟩ := GlobalTheory.T.lattice_regular_at_local_point 𝔐.X 𝔐.t.G Ω 𝔐.ξ 𝔐.Li 𝔐.M ℂ z hgen Vz MR (π j) hξ (hreg j)
      refine ⟨g, fun k => hg (b k) _ _ (hvalAt _ (hbL k)) ?_⟩
      rw [hπ j k]
      split_ifs
      · exact RootHt.ArchB.val_one hgen
      · exact RootHt.ArchB.val_zero hgen
    choose g hg using hg
    refine Fintype.linearIndependent_iff.2 fun w hw j => ?_
    have := congrArg (g j) hw
    simpa [map_sum, hg, Finset.sum_ite_eq] using this

  have hGram : ∀ (b : Fin (labelRk D s) → 𝔐.Li) (Γ : Matrix (Fin (labelRk D s)) (Fin (labelRk D s)) ℂ),
      (∀ k, b k ∈ 𝔐.M.lat q) → (𝔐.M.GramAt 𝔐.t.PP.L z b Γ ↔ Γ = gramOf h val b) := by
    intro b Γ hb
    constructor
    · rintro ⟨v, hv, hI⟩
      have e : ∀ k, v k = MR.pt (val (b k)) := fun k => by
        obtain ⟨x, hx⟩ := MR.onto (v k) (tan_of_valAt (hv k))
        have h1 := hv k
        rw [← hx] at h1
        obtain ⟨he, e2⟩ := (hev1 _ _).1 h1
        rw [hval _ he, e2, hx]
      ext p p'
      have := hI p p'
      rw [e p, e p'] at this
      exact (hHI _ _ _).1 this
    · rintro rfl
      exact ⟨fun k => MR.pt (val (b k)), fun k => hvalAt _ (hb k), fun p p' => (hHI _ _ _).2 rfl⟩

  have hb₀ : LinearIndependent Ω (Fl.b s) := by
    obtain ⟨c', u, -, -, -, hb, -⟩ := Fl.generic
    exact hb s
  obtain ⟨U, hU, b, hflag, hb⟩ := Fl.sub s q trivial
  obtain ⟨hbli, hbV⟩ := hb q trivial hU
  obtain ⟨a, ha⟩ : ∃ a : Ω, b i - a • Fl.b s i ∈ flagStep Ω (Fl.b s) i :=
    exists_sub_mem_flagStep i (hflag _ ▸ Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩)
  have hgr := FlagGrGen.gr_isGenAt 𝔐.X Ω 𝔐.ξ 𝔐.Li (𝔐.V s) (labelRk D s) (Fl.b s) b q i a hb₀ hflag ⟨hbli, hbV⟩ ha
  obtain ⟨d, hd⟩ : ∃ d : regAt 𝔐.ξ q, d • a = t := by
    have : t ∈ Submodule.span (regAt 𝔐.ξ q) {a} := hgr.2 ▸ ht.2 ▸ Submodule.mem_span_singleton_self t
    exact Submodule.mem_span_singleton.1 this
  obtain ⟨d', hd'⟩ : ∃ d' : regAt 𝔐.ξ q, d' • t = a := by
    have : a ∈ Submodule.span (regAt 𝔐.ξ q) {t} := ht.2 ▸ hgr.2 ▸ Submodule.mem_span_singleton_self a
    exact Submodule.mem_span_singleton.1 this
  have hdu : IsUnit d := by
    have e : (d : Ω) * d' = 1 := by
      have e1 : (d : Ω) * ((d' : Ω) * t) = t := by
        have e2 : (d' : Ω) * t = a := hd'
        rw [e2]
        exact hd
      have : ((d : Ω) * d' - 1) * t = 0 := by linear_combination e1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ht.1)
    exact IsUnit.of_mul_eq_one _ (Subtype.ext e : d * d' = 1)
  obtain ⟨w, rfl⟩ := hdu
  obtain ⟨hb', hs', hf'⟩ := scale_frame (regAt 𝔐.ξ q) hbli (Function.update 1 i w)
  set b' : Fin (labelRk D s) → 𝔐.Li := fun k => (((Function.update 1 i w : Fin (labelRk D s) → (regAt 𝔐.ξ q)ˣ) k :
    regAt 𝔐.ξ q) : Ω) • b k with hb'def
  have hbi : b' i = ((w : regAt 𝔐.ξ q) : Ω) • b i := by simp [hb'def]
  have h1 : b' i - t • Fl.b s i ∈ flagStep Ω (Fl.b s) i := by
    have e : b' i - t • Fl.b s i = ((w : regAt 𝔐.ξ q) : Ω) • (b i - a • Fl.b s i) := by
      have e2 : ((w : regAt 𝔐.ξ q) : Ω) * a = t := hd
      rw [hbi, smul_sub, smul_smul, e2]
    rw [e]
    exact Submodule.smul_mem _ _ ha
  obtain ⟨ν, hν, hcore⟩ := core (Lm := 𝔐.M.lat q) (φ := φ) (val := val) h0 hadd hsmul hloc h hh hp (𝔐.V s q) hVL hfr hb₀ hb'
    (hbV.trans hs'.symm) (fun s' => (hf' s').trans (hflag s')) i ht.1 h1
  refine ⟨ν, hν, fun t' ν' => ?_⟩
  have e : 𝔐.M.IsGrNorm 𝔐.t.PP.L (𝔐.V s) (Fl.b s) i z t' ν' ↔
      (∃ (b' : Fin (labelRk D s) → 𝔐.Li) (Γ : Matrix (Fin (labelRk D s)) (Fin (labelRk D s)) ℂ),
        (∀ s', flagStep Ω b' s' = flagStep Ω (Fl.b s) s') ∧ LinearIndependent Ω b' ∧
        𝔐.V s q = Submodule.span (regAt 𝔐.ξ q) (Set.range b') ∧ b' i - t' • Fl.b s i ∈ flagStep Ω (Fl.b s) i ∧
        Γ = gramOf h val b' ∧ Γ.PosDef ∧ ν' = Real.sqrt (leadMinor Γ (i + 1) / leadMinor Γ i)) := by
    constructor
    · rintro ⟨h', c', Γ, g1, ⟨g2, g3⟩, g4, g5, g6, g7⟩
      have hc' : ∀ k, c' k ∈ 𝔐.M.lat q := fun k => hVL (g3 ▸ Submodule.subset_span ⟨k, rfl⟩)
      exact ⟨c', Γ, g1, g2, g3, g4, (hGram c' Γ hc').1 g5, g6, g7⟩
    · rintro ⟨c', Γ, g1, g2, g3, g4, g5, g6, g7⟩
      have hc' : ∀ k, c' k ∈ 𝔐.M.lat q := fun k => hVL (g3 ▸ Submodule.subset_span ⟨k, rfl⟩)
      exact ⟨hgen, c', Γ, g1, ⟨g2, g3⟩, g4, (hGram c' Γ hc').2 g5, g6, g7⟩
  rw [e, hcore]
  constructor
  · rintro ⟨u, hu, ⟨a', e1, rfl⟩, e2⟩
    exact ⟨_, hu, e1 ▸ hφ a', e2⟩
  · rintro ⟨u, hu, hv, e2⟩
    obtain ⟨h', r', e3, rfl⟩ := hv
    refine ⟨_, hu, ⟨eA r', e3, ?_⟩, e2⟩
    show (Scheme.stalkClosedPointTo z).hom (eA.symm (eA r')) = _
    rw [eA.symm_apply_apply]
end GlobalTheory.CompanionTheory.Ar.GrNorm
