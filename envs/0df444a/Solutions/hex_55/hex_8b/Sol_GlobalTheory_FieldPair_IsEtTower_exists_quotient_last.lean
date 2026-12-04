-- Prove2me | solution 1 for GlobalTheory.FieldPair.IsEtTower.exists_quotient_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:08:45.253637+00:00
-- url     : https://prove2.me/submissions/67dbe9f9-e65c-417e-a7a0-72b8e0fa38bf

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_3f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientLastCoordinateEtaleTowerNormalLoca
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_FieldPair_Dominates_trans
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_e1.hex_be.Thm_GlobalTheory_FieldPair_Place_ordQ_single
import Theorems.hex_7c.hex_ad.Thm_GlobalTheory_FieldPair_Place_ord_one
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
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
import Theorems.hex_09.hex_fd.Thm_GlobalTheory_isDomain_and_isIntegrallyClosed_atPrime_of_etale
import Theorems.hex_91.hex_2c.Thm_GlobalTheory_isIntegrallyClosed_mvPolynomial_fin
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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


section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
namespace GlobalTheory.FieldPair
open CategoryTheory AlgebraicGeometry TopologicalSpace in
open scoped TensorProduct in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
open MvPolynomial in
private lemma ne_zero_of_eval₂Hom_formallyEtale {A T : Type} [CommRing A] [CommRing T] [Nontrivial T]
    {n : ℕ} (ι : A →+* T) (τ : Fin n → T) (h : (MvPolynomial.eval₂Hom ι τ).FormallyEtale) (i : Fin n) :
    τ i ≠ 0 := by
  letI := (eval₂Hom ι τ).toAlgebra
  have hE : Algebra.FormallyEtale (MvPolynomial (Fin n) A) T := h
  let g : MvPolynomial (Fin n) A →+* DualNumber T :=
    eval₂Hom ((TrivSqZeroExt.inlHom T T).comp ι)
      (fun j => TrivSqZeroExt.inl (τ j) + if j = i then DualNumber.eps else 0)
  letI := g.toAlgebra
  have hfst : (TrivSqZeroExt.fstHom T T T).toRingHom.comp g = eval₂Hom ι τ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [g]
    · intro j
      simp only [g, RingHom.comp_apply, eval₂Hom_X']
      split_ifs <;> simp
  let p : DualNumber T →ₐ[MvPolynomial (Fin n) A] T :=
    { (TrivSqZeroExt.fstHom T T T).toRingHom with
      commutes' := fun x => by
        show (TrivSqZeroExt.fstHom T T T).toRingHom.comp g x = _
        rw [hfst]; rfl }
  have hp : Function.Surjective p := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (p : DualNumber T →+* T)) := by
    refine ⟨2, le_bot_iff.mp ?_⟩
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    have ha' : a.fst = 0 := ha
    have hb' : b.fst = 0 := hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha', hb']
  intro h0
  have hc := (Algebra.FormallySmooth.liftOfSurjective (AlgHom.id _ T) p hp hnil).commutes (X i)
  have h1 : algebraMap (MvPolynomial (Fin n) A) T (X i) = 0 := by
    rw [RingHom.algebraMap_toAlgebra, eval₂Hom_X', h0]
  have h2 : algebraMap (MvPolynomial (Fin n) A) (DualNumber T) (X i) = DualNumber.eps := by
    rw [RingHom.algebraMap_toAlgebra]; simp [g, h0]
  rw [h1, h2, map_zero] at hc
  have := congrArg TrivSqZeroExt.snd hc
  simp at this
open CategoryTheory AlgebraicGeometry TopologicalSpace in
open scoped TensorProduct in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
open MvPolynomial in
private lemma formallyEtale_quotient_last {A T : Type} [CommRing A] [CommRing T] {n : ℕ}
    (ι : A →+* T) (τ : Fin (n + 1) → T) (h : (MvPolynomial.eval₂Hom ι τ).FormallyEtale) :
    (MvPolynomial.eval₂Hom ((Ideal.Quotient.mk (Ideal.span {τ (Fin.last n)})).comp ι)
      (fun i => Ideal.Quotient.mk (Ideal.span {τ (Fin.last n)}) (τ (Fin.castSucc i)))).FormallyEtale := by
  set I : Ideal T := Ideal.span {τ (Fin.last n)} with hI
  set φ := eval₂Hom ι τ with hφ
  set φ' := eval₂Hom ((Ideal.Quotient.mk I).comp ι)
    (fun i => Ideal.Quotient.mk I (τ (Fin.castSucc i))) with hφ'
  let σ : MvPolynomial (Fin (n + 1)) A →+* MvPolynomial (Fin n) A :=
    eval₂Hom C (Fin.lastCases 0 X)
  have hσ : ∀ p, φ' (σ p) = Ideal.Quotient.mk I (φ p) := by
    intro p
    show (φ'.comp σ) p = ((Ideal.Quotient.mk I).comp φ) p
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a; simp [σ, φ, φ']
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [σ, φ, φ', I, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton_self]
      · simp [σ, φ, φ']
  letI := φ.toAlgebra
  letI := φ'.toAlgebra
  have hE : Algebra.FormallyEtale (MvPolynomial (Fin (n + 1)) A) T := h
  show Algebra.FormallyEtale (MvPolynomial (Fin n) A) (T ⧸ I)
  have toT : ∀ (C' : Type) [CommRing C'] [Algebra (MvPolynomial (Fin n) A) C']
      [Algebra (MvPolynomial (Fin (n + 1)) A) C']
      (_ : ∀ p, algebraMap (MvPolynomial (Fin (n + 1)) A) C' p =
        algebraMap (MvPolynomial (Fin n) A) C' (σ p)),
      ∃ F : (T ⧸ I →ₐ[MvPolynomial (Fin n) A] C') → (T →ₐ[MvPolynomial (Fin (n + 1)) A] C'),
        Function.Bijective F ∧ ∀ f x, F f x = f (Ideal.Quotient.mk I x) := by
    intro C' _ _ _ hC
    refine ⟨fun f => { f.toRingHom.comp (Ideal.Quotient.mk I) with
      commutes' := fun p => by
        show f (Ideal.Quotient.mk I (φ p)) = _
        rw [← hσ, hC]; exact f.commutes (σ p) }, ⟨?_, ?_⟩, fun f x => rfl⟩
    · intro f₁ f₂ hf
      ext x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun hf y
    · intro g
      have hg : I ≤ RingHom.ker g.toRingHom := by
        rw [hI, Ideal.span_le, Set.singleton_subset_iff]
        show g (τ (Fin.last n)) = 0
        have : τ (Fin.last n) = algebraMap (MvPolynomial (Fin (n + 1)) A) T (X (Fin.last n)) := by
          simp [RingHom.algebraMap_toAlgebra, φ]
        rw [this, g.commutes, hC]
        simp [σ]
      refine ⟨{ Ideal.Quotient.lift I g.toRingHom hg with commutes' := fun p => ?_ }, ?_⟩
      · show (Ideal.Quotient.lift I g.toRingHom hg).comp φ' p = algebraMap _ C' p
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro a
          have := g.commutes (C a)
          rw [hC] at this
          simpa [φ', φ, σ, RingHom.algebraMap_toAlgebra] using this
        · intro i
          have := g.commutes (X (Fin.castSucc i))
          rw [hC] at this
          simpa [φ', φ, σ, RingHom.algebraMap_toAlgebra] using this
      · ext x; rfl
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ J hJ
  letI : Algebra (MvPolynomial (Fin (n + 1)) A) B :=
    ((algebraMap (MvPolynomial (Fin n) A) B).comp σ).toAlgebra
  obtain ⟨F, hF, hFa⟩ := toT B (fun p => rfl)
  obtain ⟨G, hG, hGa⟩ := toT (B ⧸ J) (fun p => rfl)
  have hbij := Algebra.FormallyEtale.comp_bijective (MvPolynomial (Fin (n + 1)) A) T J hJ
  have hcomm : ∀ f, G ((Ideal.Quotient.mkₐ _ J).comp f) = (Ideal.Quotient.mkₐ _ J).comp (F f) := by
    intro f; ext x; simp [hFa, hGa]
  constructor
  · intro f₁ f₂ hf
    apply hF.1
    apply hbij.1
    rw [← hcomm, ← hcomm, hf]
  · intro g
    obtain ⟨f, hf⟩ := hbij.2 (G g)
    obtain ⟨f', rfl⟩ := hF.2 f
    exact ⟨f', hG.1 (by rw [hcomm, hf])⟩
open CategoryTheory AlgebraicGeometry TopologicalSpace in
open scoped TensorProduct in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
private lemma isDomain_of_formallyEtale_of_isLocalRing {A B : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
    [Algebra.EssFiniteType A B] [Algebra.FormallyEtale A B] : IsDomain B := by
  obtain ⟨S, M, hS, hM⟩ := (Algebra.essFiniteType_iff_exists_subalgebra A B).1 inferInstance
  haveI : Algebra.FinitePresentation A S := Algebra.FinitePresentation.of_finiteType.mp hS
  let q : Ideal S := (IsLocalRing.maximalIdeal B).comap (algebraMap S B)
  haveI hq : q.IsPrime := Ideal.comap_isPrime _ _
  haveI : IsLocalization.AtPrime B q := by
    refine IsLocalization.of_le M _ ?_ ?_
    · intro m hm hmq
      exact (IsLocalRing.mem_maximalIdeal _).1 hmq (IsLocalization.map_units B ⟨m, hm⟩)
    · intro y hy
      by_contra hu
      exact hy ((IsLocalRing.mem_maximalIdeal _).2 hu)
  let e : Localization.AtPrime q ≃ₐ[A] B :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) B).restrictScalars A
  haveI : Algebra.FormallyEtale A (Localization.AtPrime q) := Algebra.FormallyEtale.of_equiv e.symm
  have hmem : (⟨q, hq⟩ : PrimeSpectrum S) ∈ Algebra.etaleLocus A S := by
    rw [Algebra.mem_etaleLocus_iff]; exact ‹_›
  obtain ⟨_, ⟨f, rfl⟩, hqf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmem Algebra.isOpen_etaleLocus
  haveI : Algebra.FormallyEtale A (Localization.Away f) :=
    Algebra.basicOpen_subset_etaleLocus_iff.1 hsub
  haveI : Algebra.Etale A (Localization.Away f) :=
    ⟨inferInstance, Algebra.FinitePresentation.trans A S (Localization.Away f)⟩
  have hdisj : Disjoint (Submonoid.powers f : Set S) (q : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hqf (hq.mem_of_pow_mem k hk)
  let q' : Ideal (Localization.Away f) := q.map (algebraMap S _)
  haveI hq' : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) _ q hq hdisj
  have hcomap : q'.comap (algebraMap S (Localization.Away f)) = q :=
    IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers f) _ hq hdisj
  obtain ⟨hdom, -⟩ := _root_.GlobalTheory.isDomain_and_isIntegrallyClosed_atPrime_of_etale A q' (Localization.AtPrime q')
  haveI : IsLocalization q.primeCompl (Localization.AtPrime q') := by
    have h1 : IsLocalization (q'.comap (algebraMap S (Localization.Away f))).primeCompl
        (Localization.AtPrime q') :=
      IsLocalization.isLocalization_atPrime_localization_atPrime (Submonoid.powers f) q'
    have h2 : q.primeCompl = (q'.comap (algebraMap S (Localization.Away f))).primeCompl := by
      ext x; simp only [Ideal.mem_primeCompl_iff, hcomap]
    exact h2 ▸ h1
  let e' : Localization.AtPrime q' ≃+* B :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q') B).toRingEquiv
  exact e'.symm.toMulEquiv.isDomain
end GlobalTheory.FieldPair
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.FieldPair
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
namespace GlobalTheory.FieldPair
namespace _root_.GlobalTheory.FieldPair.IsEtTower
theorem _root_.solution :
    ∀ {K L : Type} [Field K] [Field L] (cK : ℂ →+* K) (cL : ℂ →+* L) (r : ℕ) (R : Subring K)
    (T : Subring L) (ι : R →+* T) (ψ : T →+* R) (τ : Fin (r + 1) → T)
    (hT : _root_.GlobalTheory.FieldPair.IsEtTower cK R cL T ι ψ τ),
  ∃ (L' : Type) (_ : Field L') (cL' : ℂ →+* L') (T' : Subring L') (π : T →+* T') (ι' : R →+* T')
    (ψ' : T' →+* R),
    Function.Surjective π ∧ RingHom.ker π = Ideal.span {τ (Fin.last r)} ∧ τ (Fin.last r) ≠ 0 ∧
    _root_.GlobalTheory.FieldPair.IsEtTower cK R cL' T' ι' ψ' (fun i => π (τ (Fin.castSucc i))) ∧
    ψ'.comp π = ψ ∧ π.comp ι = ι' ∧
    ∀ a, (π ⟨cL a, hT.top.const_mem a⟩ : L') =
      cL' a := by
  intro K L _ _ cK cL r R T ι ψ τ hT
  have hne : τ (Fin.last r) ≠ 0 :=
    ne_zero_of_eval₂Hom_formallyEtale ι τ hT.etale _
  set I : Ideal T := Ideal.span {τ (Fin.last r)} with hI
  have hIt : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, hI, Ideal.mem_span_singleton]
    rintro ⟨u, hu⟩
    have h1 := congrArg ψ hu
    rw [map_mul, hT.zero, zero_mul, map_one] at h1
    exact one_ne_zero h1
  haveI : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hIt
  haveI : IsLocalRing T := hT.top.isLocalRing
  haveI : IsLocalRing (T ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  haveI : IsIntegrallyClosed R := hT.normal
  letI : Algebra ℂ R :=
    (cK.codRestrict R hT.base.const_mem).toAlgebra
  haveI : Algebra.EssFiniteType ℂ R :=
    hT.base.essFiniteType
  haveI : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing ℂ R
  haveI : IsIntegrallyClosed (MvPolynomial (Fin r) R) := _root_.GlobalTheory.isIntegrallyClosed_mvPolynomial_fin R r
  letI : Algebra ℂ T :=
    (cL.codRestrict T hT.top.const_mem).toAlgebra
  haveI : Algebra.EssFiniteType ℂ T :=
    hT.top.essFiniteType
  haveI : Algebra.EssFiniteType ℂ (T ⧸ I) := Algebra.EssFiniteType.comp ℂ T (T ⧸ I)
  set φ' := MvPolynomial.eval₂Hom ((Ideal.Quotient.mk I).comp ι)
    (fun i => Ideal.Quotient.mk I (τ (Fin.castSucc i))) with hφ'
  letI : Algebra (MvPolynomial (Fin r) R) (T ⧸ I) := φ'.toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin r) R) (T ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      show Ideal.Quotient.mk I (algebraMap ℂ T a) = φ' (MvPolynomial.C (algebraMap ℂ R a))
      rw [hφ', MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      congr 1
      exact Subtype.ext (hT.const a).symm
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin r) R) (T ⧸ I) :=
    Algebra.EssFiniteType.of_comp ℂ _ _
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin r) R) (T ⧸ I) :=
    formallyEtale_quotient_last ι τ hT.etale
  haveI : IsDomain (T ⧸ I) := isDomain_of_formallyEtale_of_isLocalRing (A := MvPolynomial (Fin r) R)
  set f : (T ⧸ I) →+* FractionRing (T ⧸ I) := algebraMap _ _ with hf_def
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let e : (T ⧸ I) ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf (by simpa using congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hψI : I ≤ RingHom.ker ψ := by
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact hT.zero _
  let ψQ : (T ⧸ I) →+* R := Ideal.Quotient.lift I ψ hψI
  let π : T →+* f.range := (e : (T ⧸ I) →+* f.range).comp (Ideal.Quotient.mk I)
  refine ⟨FractionRing (T ⧸ I), inferInstance, f.comp ((Ideal.Quotient.mk I).comp
    (cL.codRestrict T hT.top.const_mem)), f.range, π,
    π.comp ι, ψQ.comp (e.symm : f.range →+* (T ⧸ I)), ?_, ?_, hne, ?_, ?_, rfl, fun a => rfl⟩
  · exact e.surjective.comp Ideal.Quotient.mk_surjective
  · ext x
    simp only [RingHom.mem_ker]
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff _ e.injective]
    rfl
  · refine ⟨hT.base, hT.normal, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun a => ⟨_, rfl⟩, ?_, ?_, ?_⟩
      · exact IsLocalRing.of_surjective' (e : (T ⧸ I) →+* f.range) e.surjective
      · have h1 : (algebraMap ℂ (T ⧸ I)).EssFiniteType := RingHom.essFiniteType_algebraMap.2 inferInstance
        have h2 := h1.comp (RingHom.FiniteType.of_surjective (e : (T ⧸ I) →+* f.range)
          e.surjective).essFiniteType
        exact h2
      · intro z
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := T ⧸ I) z
        have hb' : f b ≠ 0 := (map_ne_zero_iff _ hf).2 (nonZeroDivisors.ne_zero hb)
        exact ⟨f a, ⟨a, rfl⟩, f b, ⟨b, rfl⟩, hb', div_mul_cancel₀ _ hb'⟩
    · intro a
      show f (Ideal.Quotient.mk I (ι _)) = f (Ideal.Quotient.mk I _)
      congr 2
      exact Subtype.ext (hT.const a)
    · intro a
      show ψQ (e.symm (e (Ideal.Quotient.mk I (ι a)))) = a
      rw [RingEquiv.symm_apply_apply]
      exact hT.retr a
    · intro i
      show ψQ (e.symm (e (Ideal.Quotient.mk I (τ (Fin.castSucc i))))) = 0
      rw [RingEquiv.symm_apply_apply]
      exact hT.zero _
    · have heq : MvPolynomial.eval₂Hom (π.comp ι) (fun i => π (τ (Fin.castSucc i))) =
          (e : (T ⧸ I) →+* f.range).comp φ' := by
        apply MvPolynomial.ringHom_ext <;> intro <;> simp [π, φ']
      rw [heq]
      letI := ((e : (T ⧸ I) →+* f.range).comp φ').toAlgebra
      exact Algebra.FormallyEtale.of_equiv
        { e with commutes' := fun p => rfl : (T ⧸ I) ≃ₐ[MvPolynomial (Fin r) R] f.range }
  · refine RingHom.ext fun x => ?_
    show ψQ (e.symm (e (Ideal.Quotient.mk I x))) = ψ x
    rw [RingEquiv.symm_apply_apply]
    rfl
end _root_.GlobalTheory.FieldPair.IsEtTower
end GlobalTheory.FieldPair
