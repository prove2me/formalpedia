-- Prove2me | solution 1 for GlobalTheory.GraphLocal.MaxGen.map_eq_zero_of_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:35:28.393367+00:00
-- url     : https://prove2.me/submissions/298e2cc4-3cc9-4d15-8263-2023c13454c1

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpan
import Theorems.hex_e5.hex_eb.Thm_GlobalTheory_GraphLocal_MaxGen_ringHom_eq_of_trBasis
import Theorems.hex_f6.hex_dd.Thm_GlobalTheory_GraphLocal_MaxGen_exists_extension
import Theorems.hex_9b.hex_ad.Thm_GlobalTheory_GraphLocal_MaxGen_exists_mul_mem_radical
import Theorems.hex_77.hex_a3.Thm_GlobalTheory_GraphLocal_MaxGen_inl_const
import Theorems.hex_6e.hex_1e.Thm_GlobalTheory_GraphLocal_MaxGen_tens_ringHom_ext
import Theorems.hex_4a.hex_25.Thm_GlobalTheory_GraphLocal_MaxGen_exists_tens_lift
import Theorems.hex_d4.hex_e1.Thm_GlobalTheory_GraphLocal_MaxGen_ord_pos_iff
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_91.hex_8b.Thm_GlobalTheory_Cartier_CartierDiv_Eff_eq_zero
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_Cartier_CartierDiv_VanishesOn_eq_zero
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_FieldPair_Dominates_trans
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_e1.hex_be.Thm_GlobalTheory_FieldPair_Place_ordQ_single
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_FieldPair_Place_ord_nonneg_iff
import Theorems.hex_7c.hex_ad.Thm_GlobalTheory_FieldPair_Place_ord_one
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_99.hex_23.Thm_GlobalTheory_GraphLocal_coe_toQ
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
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
import Theorems.hex_c0.hex_ec.Thm_GlobalTheory_ReducedAlg_isReduced_field_tensor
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
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
attribute [local simp] GlobalTheory.GraphLocal.coe_toQ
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GraphLocal GlobalTheory.GraphLocal.MaxGen
variable {K κ' : Type} [Field K] [Field κ'] [Algebra ℂ K] [Algebra ℂ κ']
variable {κ : Type} [Field κ] [Algebra ℂ κ]
namespace GlobalTheory.GraphLocal.MaxGen
theorem _root_.solution {k : ℕ} (R : Subring K) (π : R →+* κ) (ρ : κ →ₐ[ℂ] κ')
    (E : Place (algebraMap ℂ K)) (hER : E.Contains R) (t : E.ring) (zR : Fin k → R)
    (𝔭 : Ideal (tens (κ' := κ') (placeAlg E)))
    (hπc : ∀ a (h : algebraMap ℂ K a ∈ R), π ⟨algebraMap ℂ K a, h⟩ = algebraMap ℂ κ a)
    (hRc : ∀ a, algebraMap ℂ K a ∈ R) (hfr : ∀ f : κ, ∃ a b : R, π b ≠ 0 ∧ f * π b = π a)
    (hker : ∀ r : R, (r : K) ≠ 0 → (π r = 0 ↔ 0 < E.ord r)) (ht : Irreducible t)
    (hz : IsTranscendenceBasis ℂ fun i => π (zR i))
    (h𝔭 : 𝔭 ∈ (graphIdeal E R π ρ).minimalPrimes)
    {D : Type} [CommRing D] [IsLocalRing D] (μ : tens (κ' := κ') (placeAlg E) →+* D)
    (hμ : ∀ b, IsUnit (μ b) ↔ b ∉ 𝔭) (hg : ∀ i, μ (gens E R π ρ hER t zR i) = 0) :
    ∀ b ∈ 𝔭, μ b = 0 := by
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
  let j : R →+* E.ring := R.subtype.codRestrict E.ring fun r => hER r r.2
  obtain ⟨ι, hι⟩ := exists_extension π ((IsLocalRing.residue E.ring).comp j) (fun a => by
    by_cases ha : (a : K) = 0
    · obtain rfl : a = 0 := Subtype.ext ha
      simp
    · rw [hker a ha, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
      exact ord_pos_iff E (j a) ha) hfr
  have hmax : IsLocalRing.maximalIdeal E.ring = Ideal.span {t} := ht.maximalIdeal_eq
  let φ : IsLocalRing.ResidueField E.ring →+* D :=
    Ideal.Quotient.lift _ (μ.comp (inl κ' E)) fun a ha => by
      rw [hmax, Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      have h0 : μ (inl κ' E t) = 0 := hg 0
      rw [map_mul, RingHom.comp_apply, h0, zero_mul]
  have hφ : ∀ e, φ (IsLocalRing.residue E.ring e) = μ (inl κ' E e) := fun _ => rfl
  let ψ : κ' →+* D := μ.comp (inr E)
  let α : κ →+* D := φ.comp ι
  let β : κ →+* D := ψ.comp ρ.toRingHom
  have hαβ : ∀ a : R, α (π a) - β (π a) = μ (inl κ' E (j a) - inr E (ρ (π a))) := fun a => by
    rw [map_sub, ← hφ]
    exact congrArg (fun y => φ y - β (π a)) (hι a)
  have hmR : ∀ a : R, α (π a) - β (π a) ∈ IsLocalRing.maximalIdeal D := fun a => by
    rw [hαβ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hμ, not_not]
    exact h𝔭.1.2 (Ideal.subset_span (Or.inr ⟨a, rfl⟩))
  have hιc : ∀ a, ι (algebraMap ℂ κ a) = IsLocalRing.residue E.ring (E.const a) := fun a => by
    rw [← hπc a (hRc a), hι]
    rfl
  have heq : α = β := by
    refine ringHom_eq_of_trBasis hz α β (fun a => ?_) (fun i => ?_) (fun x => ?_)
    · change φ (ι _) = μ (inr E (ρ _))
      rw [hιc, hφ, inl_const, AlgHom.commutes]
    · rw [← sub_eq_zero, hαβ]
      exact hg i.succ
    · obtain ⟨a, b, hb, e⟩ := hfr x
      intro hu
      have hu' : IsUnit ((α x - β x) * α (π b)) := hu.mul ((IsUnit.mk0 _ hb).map α)
      have e' : (α x - β x) * α (π b) =
          (α (π a) - β (π a)) - β x * (α (π b) - β (π b)) := by
        rw [← e, map_mul, map_mul]
        ring
      rw [e'] at hu'
      exact (sub_mem (hmR a) (Ideal.mul_mem_left _ _ (hmR b))) hu'
  letI : Algebra κ (IsLocalRing.ResidueField E.ring) := ι.toAlgebra
  letI : Algebra κ κ' := ρ.toRingHom.toAlgebra
  letI : Algebra κ D := α.toAlgebra
  haveI : IsReduced (IsLocalRing.ResidueField E.ring ⊗[κ] κ') :=
    GlobalTheory.ReducedAlg.isReduced_field_tensor _ _
  let φ' : IsLocalRing.ResidueField E.ring →ₐ[κ] D := { φ with commutes' := fun _ => rfl }
  let ψ' : κ' →ₐ[κ] D := { ψ with commutes' := fun x => (RingHom.congr_fun heq x).symm }
  let χ := Algebra.TensorProduct.productMap φ' ψ'
  let u : IsLocalRing.ResidueField E.ring →ₐ[κ] IsLocalRing.ResidueField E.ring ⊗[κ] κ' :=
    Algebra.TensorProduct.includeLeft
  let v : κ' →ₐ[κ] IsLocalRing.ResidueField E.ring ⊗[κ] κ' := Algebra.TensorProduct.includeRight
  have huv : ∀ x, u (ι x) = v (ρ x) := fun x => (u.commutes x).trans (v.commutes x).symm
  obtain ⟨θ, hθ₁, hθ₂⟩ := exists_tens_lift E (u.toRingHom.comp (IsLocalRing.residue E.ring))
    v.toRingHom fun a => by
      change u (IsLocalRing.residue E.ring (E.const a)) = v _
      rw [← hιc, huv, AlgHom.commutes]
  have hχ : χ.toRingHom.comp θ = μ := by
    refine tens_ringHom_ext E (fun e => ?_) (fun b => ?_)
    · rw [RingHom.comp_apply, hθ₁, ← hφ]
      exact Algebra.TensorProduct.productMap_left_apply φ' ψ' _
    · rw [RingHom.comp_apply, hθ₂]
      exact Algebra.TensorProduct.productMap_right_apply φ' ψ' _
  have hI : graphIdeal E R π ρ ≤ RingHom.ker θ := by
    refine Ideal.span_le.2 ?_
    rintro b (⟨e, he, hb⟩ | ⟨a, hb⟩)
    · have he0 : e ≠ 0 := by
        rintro rfl
        simp [Place.ord] at he
      have hmem : e ∈ E.ring := (E.ord_nonneg_iff he0).1 he.le
      obtain rfl : b = inl κ' E ⟨e, hmem⟩ := Subtype.ext hb
      change θ _ = 0
      rw [hθ₁, RingHom.comp_apply,
        (IsLocalRing.residue_eq_zero_iff _).2 ((ord_pos_iff E ⟨e, hmem⟩ he0).1 he), map_zero]
    · obtain rfl : b = inl κ' E (j a) - inr E (ρ (π a)) := Subtype.ext hb
      change θ _ = 0
      rw [map_sub, hθ₁, hθ₂, sub_eq_zero]
      exact (congrArg u (hι a).symm).trans (huv _)
  intro b hb
  obtain ⟨s, hs, n, hn⟩ := exists_mul_mem_radical h𝔭 hb
  have h1 : θ (b * s) = 0 := IsNilpotent.eq_zero ⟨n, by rw [← map_pow]; exact hI hn⟩
  have h2 : μ b * μ s = 0 := by
    rw [← map_mul, ← hχ, RingHom.comp_apply, h1, map_zero]
  exact ((hμ s).2 hs).mul_left_eq_zero.1 h2
end GlobalTheory.GraphLocal.MaxGen
