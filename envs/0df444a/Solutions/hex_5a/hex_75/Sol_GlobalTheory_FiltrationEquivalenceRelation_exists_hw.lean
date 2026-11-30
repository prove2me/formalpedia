-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.exists_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:31:04.13176+00:00
-- url     : https://prove2.me/submissions/6b8f8afb-df08-474d-b95d-c4fde72c81a1

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_FiltrationEquivalenceRelation_ht_lt
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_FiltrationEquivalenceRelation_exists_eig
import Theorems.hex_e2.hex_4a.Thm_GlobalTheory_FiltrationEquivalenceRelation_joint
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_diag
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_7e.hex_b5.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution (h : Rep E) (S : Submodule ℂ V) [FiniteDimensional ℂ S] (hS : S ≠ ⊥) (hK : KSt E S) :
    ∃ ν : Ix p q → ℝ, ∃ v ∈ S, v ≠ 0 ∧ Hw E ν v := by
  set T : Module.End ℂ V := ∑ a, (ht a : ℂ) • E a a with hT
  have hTS : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]
    exact S.sum_mem fun a _ => S.smul_mem _ (hK a a (sb_refl a) x hx)
  have hTc : ∀ c d x, T (E c d x) = E c d (T x) + ((ht c : ℂ) - ht d) • E c d x := by
    intro c d x
    simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h.diag _ c d,
      smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, mul_sub, Finset.sum_sub_distrib]
    simp
  have hfin : {c : ℂ | ∃ v ∈ S, v ≠ 0 ∧ T v = c • v}.Finite := by
    refine (Module.End.finite_hasEigenvalue (T.restrict hTS)).subset ?_
    rintro c ⟨v, hv, hv0, hc⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨v, hv⟩) ⟨?_, fun h => hv0 (congrArg Subtype.val h)⟩
    rw [Module.End.mem_eigenspace_iff]
    exact Subtype.ext hc
  obtain ⟨c, ⟨v, hv, hv0, hc⟩, hmax⟩ := Set.exists_max_image _ Complex.re hfin (exists_eig T S hS hTS)
  haveI : FiniteDimensional ℂ ↥(S ⊓ T.eigenspace c) := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨w, hw, hw0, hw'⟩ := joint (fun a => E a a)
    (fun i j x => by
      rw [h.diag]
      by_cases hij : i = j <;> simp [hij]) _ (S ⊓ T.eigenspace c) inferInstance rfl
    (fun h => hv0 (by
      have : v ∈ S ⊓ T.eigenspace c := ⟨hv, Module.End.mem_eigenspace_iff.mpr hc⟩
      rwa [h, Submodule.mem_bot] at this))
    (fun j y hy => ⟨hK j j (sb_refl j) y hy.1, Module.End.mem_eigenspace_iff.mpr (by
      rw [hTc, Module.End.mem_eigenspace_iff.mp hy.2, map_smul]; simp)⟩)
  choose ν hν using hw'
  refine ⟨fun a => (ν a).re, w, hw.1, hw0, fun a => ?_, fun a b hab => ?_⟩
  · rw [h.real hw0 (hν a)]; exact hν a
  · by_contra hne
    have := hmax (c + ((ht a : ℂ) - ht b)) ⟨E a b w, hK a b (posC_sb hab) w hw.1, hne, by
      rw [hTc, Module.End.mem_eigenspace_iff.mp hw.2, map_smul, add_smul]⟩
    have h2 := ht_lt hab
    simp at this
    linarith
end GlobalTheory.FiltrationEquivalenceRelation
