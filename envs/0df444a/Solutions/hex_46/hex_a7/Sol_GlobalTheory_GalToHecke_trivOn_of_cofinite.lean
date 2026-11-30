-- Prove2me | solution 1 for GlobalTheory.GalToHecke.trivOn_of_cofinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:56:20.377386+00:00
-- url     : https://prove2.me/submissions/c1ea96c5-d3b2-4c07-ab57-1e651d13e64d

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_GalToHecke_exp_neg_one_lt_one
import Theorems.hex_f6.hex_08.Thm_GlobalTheory_GalToHecke_locK_eq_of_tame
import Theorems.hex_8c.hex_52.Thm_GlobalTheory_GalToHecke_exists_approx
import Theorems.hex_45.hex_5a.Thm_GlobalTheory_GalToHecke_mem_aboveF
import Theorems.hex_34.hex_68.Thm_GlobalTheory_GalToHecke_valuation_up
import Theorems.hex_20.hex_aa.Thm_GlobalTheory_GalToHecke_resFin_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_HeckeProduct_finite_ordF
import Theorems.hex_58.hex_23.Thm_GlobalTheory_HeckeProduct_locK_unr
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_HeckeProduct_productRule
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_12.hex_ac.Thm_GlobalTheory_RingCls_IsRingKer_inf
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr GlobalTheory.AntiLAdic
open scoped Pointwise
open GlobalTheory GlobalTheory.GalToHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.GalToHecke
theorem _root_.solution (hr : ∀ (P : HeightOneSpectrum (𝓞 E)) (k : Fˣ), ordF P (upF F k) = ordF (P.under (𝓞 F)) k)
    (χ : HChar E) (htame : ∀ P, χ.TameAt P) (hinf : ∀ w y, χ.locInf w y = 1) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hu : ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) ∉ T → χ.UnrAt P)
    (hv : ∀ v, v ∉ T → ∏ P ∈ aboveF (L := E) F v, χ.val P = 1) : χ.TrivOn F := by
  classical
  have h0 : ∀ v, v ∉ T → ∀ k, χ.resFin v k = 1 := fun v hvT k => by
    rw [resFin_eq, Finset.prod_congr rfl (g := fun P => χ.val P ^ ordF v k) fun P hP => by
      have e := mem_aboveF.1 hP
      rw [GlobalTheory.HeckeProduct.locK_unr χ (hu P (e ▸ hvT)), hr, e], Finset.prod_zpow, hv v hvT, one_zpow]
  have h1 : ∀ k : Fˣ, ∏ v ∈ T, χ.resFin v k = 1 := fun k => by
    let T' := T ∪ (GlobalTheory.HeckeProduct.finite_ordF k).toFinset
    have hS : ∀ P : HeightOneSpectrum (𝓞 E), P ∈ T'.biUnion (aboveF (L := E) F) ↔ P.under (𝓞 F) ∈ T' := fun P => by
      simp [Finset.mem_biUnion, mem_aboveF, -Finset.mem_union]
    have h := GlobalTheory.HeckeProduct.productRule χ (T'.biUnion (aboveF (L := E) F))
      (fun P hP => hu P fun hm => hP ((hS P).2 (Finset.mem_union_left _ hm))) (upF F k)
    have hi : χ.inf (upF F k) = 1 := by
      show χ.1 (infDiag _) = 1
      rw [infDiag, MonoidHom.finsetProd_apply, map_prod]
      exact Finset.prod_eq_one fun w _ => hinf w _
    have hf : (∏ᶠ (P : HeightOneSpectrum (𝓞 E)) (_ : P ∉ T'.biUnion (aboveF (L := E) F)),
        χ.val P ^ ordF P (upF F k)) = 1 := by
      refine finprod_eq_one_of_forall_eq_one fun P => ?_
      by_cases hP : P ∈ T'.biUnion (aboveF (L := E) F)
      · exact finprod_eq_if.trans (if_neg (not_not.2 hP))
      rw [finprod_eq_if, if_pos hP]
      have : ordF (P.under (𝓞 F)) k = 0 := by
        by_contra hne
        exact hP ((hS P).2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hne)))
      rw [hr, this, zpow_zero]
    rw [hi, hf, one_mul, mul_one, Finset.prod_biUnion (fun v _ v' _ hne => Finset.disjoint_left.2 fun P h1 h2 =>
      hne ((mem_aboveF.1 h1).symm.trans (mem_aboveF.1 h2)))] at h
    rw [← h]
    simp only [← resFin_eq]
    exact Finset.prod_subset Finset.subset_union_left fun v _ hvT => h0 v hvT k
  have h2 : ∀ v (x y : Fˣ), v.valuation F ((y : F) - x) ≤ WithZero.exp (-1 : ℤ) * v.valuation F (x : F) →
      χ.resFin v y = χ.resFin v x := fun v x y hxy => by
    rw [resFin_eq, resFin_eq]
    refine Finset.prod_congr rfl fun P hP => locK_eq_of_tame χ (htame P) _ _ ?_
    change P.valuation E (algebraMap F E y - algebraMap F E x) ≤ _ * P.valuation E (algebraMap F E x)
    rw [← map_sub, valuation_up hr, valuation_up hr, mem_aboveF.1 hP]
    exact hxy
  refine ⟨fun v k => ?_, fun w k => ?_⟩
  · by_cases hvT : v ∈ T
    swap
    · exact h0 v hvT k
    have key : ∀ (a : 𝓞 F) (ha : (a : F) ≠ 0), χ.resFin v (Units.mk0 (a : F) ha) = 1 := by
      intro a ha
      have ha' : a ≠ 0 := fun h => ha (by simp [h])
      obtain ⟨y, hy⟩ := exists_approx T (fun u => if u = v then a else 1)
        (fun u => by split_ifs; exacts [ha', one_ne_zero])
      have hP := hy v hvT
      simp only [if_true] at hP
      have hy0 : (y : F) ≠ 0 := by
        intro h0
        rw [h0, zero_sub, Valuation.map_neg] at hP
        have hpos : 0 < v.valuation F (a : F) := zero_lt_iff.2 (by simpa using ha')
        have := mul_lt_mul_of_pos_right exp_neg_one_lt_one hpos
        rw [one_mul] at this
        exact absurd hP (not_le.2 this)
      rw [← h2 v (Units.mk0 (a : F) ha) (Units.mk0 (y : F) hy0) hP, ← h1 (Units.mk0 (y : F) hy0)]
      symm
      refine Finset.prod_eq_single_of_mem v hvT fun u hu hne => ?_
      have h3 := hy u hu
      simp only [if_neg hne] at h3
      rw [h2 u 1 _ (by simpa using h3), map_one]
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 F) (k : F)
    have hb0 : (b : F) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
    have ha0 : (a : F) ≠ 0 := by
      intro h
      apply k.ne_zero
      rw [← hab]
      change (a : F) / _ = 0
      rw [h, zero_div]
    have hx : k = Units.mk0 (a : F) ha0 * (Units.mk0 (b : F) hb0)⁻¹ := by
      apply Units.ext
      rw [← hab, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]; rfl
    rw [hx, map_mul, map_inv, key, key, inv_one, mul_one]
  · rw [HChar.resInf, MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one fun w' _ => hinf w' _
end GlobalTheory.GalToHecke
