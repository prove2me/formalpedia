-- Prove2me | solution 1 for GlobalTheory.FieldPair.TowerTrdeg.trBasis_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:09:35.057425+00:00
-- url     : https://prove2.me/submissions/40c48dbf-fd15-44c4-bcad-6d4af8c6366f

import Mathlib
import Theorems.hex_a5.hex_a1.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_differentialIndependence__cbb5df32627f
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_5a.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_TrdegPf
import Definitions.hex_e3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleTowerTrBasisAppendCoordinates
import Theorems.hex_e3.hex_e0.Thm_GlobalTheory_FieldPair_TowerTrdeg_exists_basis
import Theorems.hex_3a.hex_51.Thm_GlobalTheory_FieldPair_TowerTrdeg_exists_derivation
import Theorems.hex_48.hex_09.Thm_GlobalTheory_FieldPair_TowerTrdeg_derivation_eq_zero
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_FieldPair_Dominates_trans
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_e1.hex_be.Thm_GlobalTheory_FieldPair_Place_ordQ_single
import Theorems.hex_7c.hex_ad.Thm_GlobalTheory_FieldPair_Place_ord_one
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_a8.hex_fe.Thm_GlobalTheory_rank_kaehler_eq_trdeg
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FieldPair.Place.ordQ_single
attribute [local simp] GlobalTheory.FieldPair.Place.ord_one
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.TowerTrdeg
namespace GlobalTheory.FieldPair.TowerTrdeg
theorem _root_.solution : ∀ {K L : Type} [Field K] [Field L] (cK : ℂ →+* K) (cL : ℂ →+* L) (n r : ℕ)
    (R : Subring K) (T : Subring L) (ι : R →+* T) (ψ : T →+* R) (τ : Fin r → T) (x : Fin n → R),
    IsEtTower cK R cL T ι ψ τ → TrBasis cK (fun i => (x i : K)) →
    TrBasis cL (Fin.append (fun i => (τ i : L)) (fun i => (ι (x i) : L))) := by
  intro K L _ _ cK cL n r R T ι ψ τ x h hx
  classical
  letI := cK.toAlgebra
  letI := cL.toAlgebra
  obtain ⟨b, hb⟩ := exists_basis cK _ hx
  have hιinj : Function.Injective ι := Function.LeftInverse.injective h.retr
  haveI : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨a, ha, c, hcR, hc0, e⟩ := h.base.frac z
    exact ⟨⟨a, ha⟩, ⟨c, hcR⟩, by show z = a / c; rw [eq_div_iff hc0]; exact e⟩
  let j : R →+* L := T.subtype.comp ι
  have hj : Function.Injective j := Subtype.val_injective.comp hιinj
  let ι' : K →+* L := IsFractionRing.lift hj
  have hι' : ∀ a : R, ι' (a : K) = (ι a : L) := fun a => IsFractionRing.lift_algebraMap hj a
  have hcst : ∀ a : ℂ, ι' (cK a) = cL a := fun a =>
    (hι' ⟨cK a, h.base.const_mem a⟩).trans (h.const a)
  let P := MvPolynomial (Fin r) R
  let eP : P →+* T := MvPolynomial.eval₂Hom ι τ
  letI : Algebra P T := eP.toAlgebra
  haveI : Algebra.FormallyEtale P T := h.etale
  haveI : IsFractionRing T L := IsFractionRing.of_field T L fun z => by
    obtain ⟨a, ha, c, hcT, hc0, e⟩ := h.top.frac z
    exact ⟨⟨a, ha⟩, ⟨c, hcT⟩, by show z = a / c; rw [eq_div_iff hc0]; exact e⟩
  haveI : Algebra.FormallyEtale T L := .of_isLocalization (nonZeroDivisors T)
  letI : Algebra P L := (T.subtype.comp eP).toAlgebra
  haveI : IsScalarTower P T L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FormallyEtale P L := .comp P T L
  have hPC : ∀ a : R, algebraMap P L (MvPolynomial.C a) = (ι a : L) := fun a =>
    congrArg Subtype.val (MvPolynomial.eval₂Hom_C ι τ a)
  have hPX : ∀ i, algebraMap P L (MvPolynomial.X i) = (τ i : L) := fun i =>
    congrArg Subtype.val (MvPolynomial.eval₂Hom_X' ι τ i)

  have exD : ∀ (d : Derivation ℂ K K) (v : Fin r → L), ∃ D : Derivation ℂ L L,
      (∀ a : R, D (ι a : L) = ι' (d a)) ∧ ∀ i, D (τ i : L) = v i := by
    intro d v
    let g : P →+* DualNumber L := MvPolynomial.eval₂Hom ((dualHom ι' d).comp R.subtype)
      fun i => TrivSqZeroExt.inl (τ i : L) + TrivSqZeroExt.inr (v i)
    have gC : ∀ a : R, g (MvPolynomial.C a) =
        TrivSqZeroExt.inl (ι' a) + TrivSqZeroExt.inr (ι' (d a)) := fun a => by
      simp only [g]; rw [MvPolynomial.eval₂Hom_C]; rfl
    have gX : ∀ i, g (MvPolynomial.X i) = TrivSqZeroExt.inl (τ i : L) + TrivSqZeroExt.inr (v i) :=
      fun i => by simp only [g]; rw [MvPolynomial.eval₂Hom_X']
    have hfst : (TrivSqZeroExt.fstHom L L L).toRingHom.comp g = algebraMap P L := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [hPC a, RingHom.comp_apply, gC, ← hι' a]
        simp
      · intro i
        rw [hPX i, RingHom.comp_apply, gX]
        simp
    obtain ⟨D, hD⟩ := exists_derivation g hfst fun a => ⟨MvPolynomial.C ⟨cK a, h.base.const_mem a⟩,
      (hPC _).trans (h.const a), by
        rw [gC]
        have e2 : d (cK a) = 0 := Derivation.map_algebraMap d a
        simp [e2]⟩
    refine ⟨D, fun a => ?_, fun i => ?_⟩
    · rw [← hPC, hD, gC]; simp
    · rw [← hPX, hD, gX]; simp
  choose Dof hDof1 hDof2 using exD
  set y : Fin (r + n) → L := Fin.append (fun i => (τ i : L)) (fun i => (ι (x i) : L)) with hy
  let dK : Fin n → Derivation ℂ K K := fun k => (b.coord k).compDer (KaehlerDifferential.D ℂ K)
  have hdK : ∀ k k', dK k (x k' : K) = if k = k' then 1 else 0 := by
    intro k k'
    show b.coord k (KaehlerDifferential.D ℂ K (x k')) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hkk : k = k'
    · subst hkk; simp
    · rw [if_neg (Ne.symm hkk), if_neg hkk]
  let Dfam : Fin (r + n) → Derivation ℂ L L :=
    Fin.addCases (fun i => Dof 0 (Pi.single i 1)) (fun k => Dof (dK k) 0)
  have hval : ∀ m m', Dfam m (y m') = if m = m' then 1 else 0 := by
    intro m m'
    induction m using Fin.addCases with
    | left i =>
      induction m' using Fin.addCases with
      | left i' =>
        simp only [Dfam, hy, Fin.addCases_left, Fin.append_left, hDof2, Pi.single_apply]
        by_cases hii : i = i'
        · subst hii; simp
        · rw [if_neg (Ne.symm hii), if_neg]
          intro e; exact hii (Fin.castAdd_injective _ _ e)
      | right k' =>
        have hne : Fin.castAdd n i ≠ Fin.natAdd r k' := by
          rw [Ne, Fin.ext_iff]; simp; omega
        simp only [Dfam, hy, Fin.addCases_left, Fin.append_right, hDof1, if_neg hne]
        simp
    | right k =>
      induction m' using Fin.addCases with
      | left i' =>
        have hne : Fin.natAdd r k ≠ Fin.castAdd n i' := by
          rw [Ne, Fin.ext_iff]; simp; omega
        simp only [Dfam, hy, Fin.addCases_right, Fin.append_left, hDof2, if_neg hne]
        simp
      | right k' =>
        simp only [Dfam, hy, Fin.addCases_right, Fin.append_right, hDof1, hdK]
        by_cases hkk : k = k'
        · subst hkk; simp
        · rw [if_neg hkk, if_neg, map_zero]
          intro e; exact hkk (Fin.natAdd_injective _ _ e)
  have hlin : LinearIndependent L (fun m => KaehlerDifferential.D ℂ L (y m)) := by
    let F : Ω[L⁄ℂ] →ₗ[L] (Fin (r + n) → L) :=
      LinearMap.pi fun m => (Dfam m).liftKaehlerDifferential
    refine LinearIndependent.of_comp F ?_
    convert (Pi.basisFun L (Fin (r + n))).linearIndependent using 1
    funext m' m
    simp only [Function.comp_apply, F, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D,
      hval, Pi.basisFun_apply, Pi.single_apply]
  have hind : AlgebraicIndependent ℂ y := _root_.P2M_ReciprocityTheory_ChartRestriction_G_AR_differentialIndependence__cbb5df32627f ℂ L (r + n) y hlin
  have uniq : ∀ D : Derivation ℂ L L, (∀ m, D (y m) = 0) → D = 0 := by
    intro D hD0
    have h1 : ∀ i, D (τ i : L) = 0 := fun i => by
      have := hD0 (Fin.castAdd n i); rwa [hy, Fin.append_left] at this
    have h2 : ∀ k, D (ι (x k) : L) = 0 := fun k => by
      have := hD0 (Fin.natAdd r k); rwa [hy, Fin.append_right] at this
    have hK : ∀ a : K, D (ι' a) = 0 := by
      letI : Algebra K L := ι'.toAlgebra
      haveI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun a => (hcst a).symm
      let D' : Derivation ℂ K L := Derivation.mk'
        { toFun := fun a => D (ι' a)
          map_add' := fun a c => by simp only [map_add]
          map_smul' := fun a c => by
            simp only [RingHom.id_apply]
            rw [Algebra.smul_def, map_mul,
              show ι' (algebraMap ℂ K a) = algebraMap ℂ L a from hcst a, ← Algebra.smul_def,
              D.map_smul] }
        fun a c => by
          show D (ι' (a * c)) = a • D (ι' c) + c • D (ι' a)
          rw [map_mul, Derivation.leibniz, Algebra.smul_def a, Algebra.smul_def c,
            RingHom.algebraMap_toAlgebra, smul_eq_mul, smul_eq_mul]
      have hz : D'.liftKaehlerDifferential = 0 := b.ext fun k => by
        rw [hb, Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
        show D (ι' (x k : K)) = 0
        rw [hι']; exact h2 k
      intro a
      have e := congrArg (fun E => E (KaehlerDifferential.D ℂ K a)) hz
      simp only [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at e
      exact e
    refine derivation_eq_zero (P := P) D fun p => ?_
    induction p using MvPolynomial.induction_on with
    | C a => rw [hPC, ← hι']; exact hK _
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [map_mul, Derivation.leibniz, hp, hPX, h1, smul_zero, smul_zero, add_zero]
  have hspan : Submodule.span L (Set.range fun m => KaehlerDifferential.D ℂ L (y m)) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hD : f.compDer (KaehlerDifferential.D ℂ L) = 0 := uniq _ fun m =>
      hle (Submodule.subset_span ⟨m, rfl⟩)
    apply hf0
    refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℂ L) fun l => ?_
    have e := congrArg (fun E : Derivation ℂ L L => E l) hD
    simpa using e
  have hess : Algebra.EssFiniteType ℂ L := by
    letI : Algebra ℂ T := (cL.codRestrict T h.top.const_mem).toAlgebra
    haveI : Algebra.EssFiniteType ℂ T := h.top.essFiniteType
    haveI : IsScalarTower ℂ T L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.EssFiniteType T L := .of_isLocalization L (nonZeroDivisors T)
    exact .comp ℂ T L
  have hrank : Algebra.trdeg ℂ L ≤ Cardinal.mk (Fin (r + n)) := by
    rw [← rank_kaehler_eq_trdeg, ← rank_top, ← hspan]
    exact (rank_span_le _).trans Cardinal.mk_range_le
  exact hind.isTranscendenceBasis_of_trdeg_le_of_finite hrank
end GlobalTheory.FieldPair.TowerTrdeg
