-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.IntersectionNumberLength.interNum_eq_sum_length_mul_interNumRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:30:31.011007+00:00
-- url     : https://prove2.me/submissions/5b71ed3a-42fc-43bc-aa6a-e2df4400c1cb

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportPushforwardSubsetImageOfIsClosedImmersion
import Definitions.hex_aa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIntersectionNumberEqGenericRankMulStatement
import Definitions.hex_9d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimAddOneLeOfSsubset
import Definitions.hex_b7.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthStalkNeTopOfNoGenerisation
import Definitions.hex_73.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthStalkReducedClosedGenericPointEqRank
import Definitions.hex_1c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_InterNumEqSumLengthMulInterNumRed
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_IntersectionNumberLength_dim_add_one_le
import Theorems.hex_84.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_IntersectionNumberLength_length_stalk_ne_top
import Theorems.hex_6e.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_IntersectionNumberLength_length_stalk_pushforward_generic
import Theorems.hex_a1.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_IntersectionNumberLength_lt_of_add_one_le_natCast
import Theorems.hex_38.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_IntersectionNumberLength_length_stalk_eq_zero_of_notMem
import Theorems.hex_7c.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_IntersectionNumberLength_dim_closure_le_suppDim
import Theorems.hex_45.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_IntersectionNumberLength_eq_of_mem_closure
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_IntersectionNumberLength_interNumRed_eq_zero
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a1.hex_48.Thm_GlobalTheory_IsAmpleLB_pull_of_isClosedImmersion
import Theorems.hex_fc.hex_5a.Thm_GlobalTheory_IsNef_pull_of_isClosedImmersion
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_ed.hex_3b.Thm_GlobalTheory_ProjSpace_isProjOver_comp_of_isClosedImmersion
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_53.hex_d0.Thm_GlobalTheory_ProperFinite_isFiniteQC_pushforward
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_34.hex_2f.Thm_GlobalTheory_QCoh_devissage
import Theorems.hex_63.hex_f3.Thm_GlobalTheory_QCoh_exact_iff_stalkLinear
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_92.hex_5b.Thm_GlobalTheory_QCoh_stalkLinear_injective
import Theorems.hex_da.hex_5a.Thm_GlobalTheory_QCoh_stalkLinear_surjective
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_a2.hex_f9.Thm_GlobalTheory_QCoh_suppDim_le_of_epi
import Theorems.hex_35.hex_ad.Thm_GlobalTheory_QCoh_suppDim_le_of_mono
import Theorems.hex_01.hex_43.Thm_GlobalTheory_QCoh_support_eq_empty_iff
import Theorems.hex_d8.hex_8a.Thm_GlobalTheory_QCoh_support_subset_of_epi
import Theorems.hex_68.hex_c6.Thm_GlobalTheory_QCoh_support_subset_of_mono
import Theorems.hex_75.hex_16.Thm_GlobalTheory_QCoh_topologicalKrullDim_mono
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_73.hex_14.Thm_GlobalTheory_T_lineBundleIntersectionNumber_eq_genericRank_mul
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_8d.hex_20.Thm_GlobalTheory_VB_lt_of_add_one_le_natCast
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c5.hex_95.Thm_GlobalTheory_interNumOn_def
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_57.hex_93.Thm_GlobalTheory_interNumRed_def
import Theorems.hex_0f.hex_0c.Thm_GlobalTheory_interNumSub_def
import Theorems.hex_18.hex_c3.Thm_GlobalTheory_interNum_eq_zero_of_isProjOver
import Theorems.hex_27.hex_14.Thm_GlobalTheory_interNum_eq_zero_of_isZero
import Theorems.hex_76.hex_a1.Thm_GlobalTheory_interNum_pushforward_of_isClosedImmersion
import Theorems.hex_61.hex_83.Thm_GlobalTheory_interNum_shortExact
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_isNoetherian_of_isProjOver
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_c9.hex_5d.Thm_GlobalTheory_support_pushforward_subset_image_of_isClosedImmersion
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.IntersectionNumberLength
open QCoh
variable {κ : Type} [Field κ] {X : Scheme.{0}} [Algebra κ Γ(X, ⊤)]
namespace GlobalTheory.CompanionTheory.Ar.IntersectionNumberLength
theorem _root_.solution : ∀ (κ : Type) [Field κ] (X : Scheme.{0}) [Algebra κ Γ(X, ⊤)], IsProjOver (strHom κ X) → ∀ (ι : Type) [Fintype ι] (P : ι → LB X), (∀ i, (P i).IsLB) → ∀ (F : X.Modules) [GlobalTheory.QCoh.IsFiniteQC F], GlobalTheory.QCoh.suppDim F ≤ (Fintype.card ι : ℕ) → ∀ S : Finset X, (∀ w ∈ GlobalTheory.QCoh.support F, topologicalKrullDim (closure ({w} : Set X)) = (Fintype.card ι : ℕ) → w ∈ S) → interNum κ F P = ∑ w ∈ S, ((Module.length (X.presheaf.stalk w) (F.presheaf.stalk w :)).toNat : ℤ) * interNumRed κ (⟨closure {w}, isClosed_closure⟩ : Closeds _) P := by
  intro κ _ X _ hp ι _ P hP F hF
  have hf := algebraMap_eq_strHom κ X
  haveI : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_isProjOver hp
  obtain ⟨_, A, hA⟩ := isProper_and_exists_isAmpleLB_of_isProjOver hp
  set n := Fintype.card ι with hn
  let term : X.Modules → X → ℤ := fun E w ↦
    ((Module.length (X.presheaf.stalk w) (E.presheaf.stalk w :)).toNat : ℤ) *
      interNumRed κ (⟨closure {w}, isClosed_closure⟩ : Closeds _) P

  have hsmall : ∀ (E : X.Modules) (w : X), topologicalKrullDim (closure ({w} : Set X)) < n →
      term E w = 0 := fun E w h ↦ by
    simp only [term, interNumRed_eq_zero κ hp hP ⟨closure {w}, isClosed_closure⟩ h, mul_zero]
  have hout : ∀ (E : X.Modules) (w : X), w ∉ support E → term E w = 0 := fun E w h ↦ by
    simp only [term, length_stalk_eq_zero_of_notMem h, ENat.toNat_zero, Nat.cast_zero, zero_mul]
  let Q : X.Modules → Prop := fun E ↦ suppDim E ≤ n → ∀ S : Finset X,
    (∀ w ∈ support E, topologicalKrullDim (closure ({w} : Set X)) = n → w ∈ S) →
      interNum κ E P = ∑ w ∈ S, term E w
  suffices H : Q F from H
  refine GlobalTheory.QCoh.devissage X Q ?_ ?_ ?_ F hF
  · intro E hE _ S _
    rw [interNum_eq_zero_of_isZero κ hE hP]
    refine (Finset.sum_eq_zero fun w _ ↦ hout E w ?_).symm
    rw [support_eq_empty_iff.2 hE]
    exact Set.notMem_empty w
  · intro C hC h₁ h₃ Q₁ Q₃ hd S hS
    haveI := h₁
    haveI := h₃
    haveI := hC.mono_f
    haveI := hC.epi_g
    have hd₁ : suppDim C.X₁ ≤ n := (suppDim_le_of_mono C.f).trans hd
    have hd₃ : suppDim C.X₃ ≤ n := (suppDim_le_of_epi C.g).trans hd
    rw [interNum_shortExact hC hP (finiteCohTwists_of_isProjOver hf _ hp)
        (finiteCohTwists_of_isProjOver hf _ hp),
      Q₁ hd₁ S (fun w hw ↦ hS w (support_subset_of_mono C.f hw)),
      Q₃ hd₃ S (fun w hw ↦ hS w (support_subset_of_epi C.g hw)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : topologicalKrullDim (closure ({w} : Set X)) < n
    · rw [hsmall _ _ hw, hsmall _ _ hw, hsmall _ _ hw, add_zero]
    have hfin : ∀ (E : X.Modules) [IsFiniteQC E], suppDim E ≤ n →
        Module.length (X.presheaf.stalk w) (E.presheaf.stalk w :) ≠ ⊤ := fun E _ hE ↦ by
      by_cases hm : w ∈ support E
      · have he : topologicalKrullDim (closure ({w} : Set X)) = n :=
          le_antisymm ((dim_closure_le_suppDim hm).trans hE) (not_lt.1 hw)
        exact length_stalk_ne_top E w (eq_of_mem_closure hE he)
      · rw [length_stalk_eq_zero_of_notMem hm]; exact ENat.zero_ne_top
    have hex := Module.length_eq_add_of_exact (stalkLinear C.f w) (stalkLinear C.g w)
      (stalkLinear_injective C.f w) (stalkLinear_surjective C.g w)
      ((exact_iff_stalkLinear C).1 hC.exact w)
    simp only [term]
    rw [hex, ENat.toNat_add (hfin C.X₁ hd₁) (hfin C.X₃ hd₃)]
    push_cast
    ring
  · intro Z hZ hsm G hG hd S hS
    haveI := hG
    haveI := isIntegral_red hZ
    have hAV : IsAmpleLB (A.pull (redι Z)) := hA.pull_of_isClosedImmersion _
    haveI hFq : IsFiniteQC ((Scheme.Modules.pushforward (redι Z)).obj G) :=
      ProperFinite.isFiniteQC_pushforward (redι Z) hAV G
    have hsupp : support ((Scheme.Modules.pushforward (redι Z)).obj G) ⊆ (Z : Set X) :=
      (support_pushforward_subset_image_of_isClosedImmersion (redι Z) G).trans
        ((Set.image_subset_range _ _).trans (range_redι Z).le)
    by_cases hss : support ((Scheme.Modules.pushforward (redι Z)).obj G) = (Z : Set X)
    swap
    · exact hsm _ hFq (ssubset_of_subset_of_ne hsupp hss) hd S hS
    have hdZ : topologicalKrullDim (Z : Set X) ≤ n := by
      rw [← hss]; exact hd

    have hlt : ∀ w ∈ support ((Scheme.Modules.pushforward (redι Z)).obj G),
        closure ({w} : Set X) ≠ Z → topologicalKrullDim (closure ({w} : Set X)) < n := by
      intro w hw hne
      have hwZ : closure ({w} : Set X) ⊆ Z :=
        Z.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 (hsupp hw))
      have h1 := dim_add_one_le isClosed_closure isIrreducible_singleton.closure hZ
        (ssubset_of_subset_of_ne hwZ hne)
      exact lt_of_add_one_le_natCast (h1.trans hdZ)
    rcases lt_or_eq_of_le hdZ with hZlt | hZeq
    · rw [interNum_eq_zero_of_isProjOver hf _ hp (by rw [suppDim, hss]; exact hZlt) hP]
      refine (Finset.sum_eq_zero fun w _ ↦ ?_).symm
      by_cases hw : w ∈ support ((Scheme.Modules.pushforward (redι Z)).obj G)
      · refine hsmall _ _ (lt_of_le_of_lt (topologicalKrullDim_mono ?_) hZlt)
        exact Z.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 (hsupp hw))
      · exact hout _ _ hw
    set η := redι Z (genericPoint (Scheme.IdealSheafData.vanishingIdeal Z).subscheme) with hη
    have hcl : closure ({η} : Set X) = Z := by
      rw [hη, ← Set.image_singleton, (redι Z).isClosedEmbedding.closure_image_eq,
        (genericPoint_spec _).def, Set.image_univ, range_redι]
    have hηs : η ∈ support ((Scheme.Modules.pushforward (redι Z)).obj G) := by
      rw [hss]; exact (range_redι Z).le ⟨_, rfl⟩
    rw [Finset.sum_eq_single_of_mem η (hS η hηs (by rw [hcl]; exact hZeq)) fun w _ hne ↦ ?_]
    swap
    · by_cases hw : w ∈ support ((Scheme.Modules.pushforward (redι Z)).obj G)
      · refine hsmall _ _ (hlt w hw fun e ↦ hne ?_)
        exact (inseparable_iff_closure_eq.2 (e.trans hcl.symm)).eq
      · exact hout _ _ hw
    simp only [term]
    rw [length_stalk_pushforward_generic Z G, ENat.toNat_natCast]
    have hC : (⟨closure {η}, isClosed_closure⟩ : Closeds X) = Z := Closeds.ext hcl
    rw [hC]
    letI : Algebra κ Γ((Scheme.IdealSheafData.vanishingIdeal Z).subscheme, ⊤) :=
      algebraΓOfHom (redι Z ≫ strHom κ X)
    have hfZ : ∀ r : κ, (redι Z).appTop (algebraMap κ Γ(X, ⊤) r) =
        algebraMap κ Γ((Scheme.IdealSheafData.vanishingIdeal Z).subscheme, ⊤) r := fun r ↦ by
      rw [hf r]; rfl
    have hstr : strHom κ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme = redι Z ≫ strHom κ X :=
      strHom_eq fun _ ↦ rfl
    have hpZ : IsProjOver (strHom κ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme) := by
      rw [hstr]; exact ProjSpace.isProjOver_comp_of_isClosedImmersion _ hp
    have hdimZ : topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ≤
        (Fintype.card ι : ℕ) := by
      rw [topologicalKrullDim_red]; exact hdZ
    rw [interNum_pushforward_of_isClosedImmersion hfZ G hP,
      GlobalTheory.T.lineBundleIntersectionNumber_eq_genericRank_mul κ _ hpZ ι hdimZ G _ (fun i ↦ pull_isLB (hP i) _), interNumRed_def, interNumSub_def,
      interNumOn_def, interNum_pushforward_of_isClosedImmersion hfZ _ hP]
end GlobalTheory.CompanionTheory.Ar.IntersectionNumberLength
