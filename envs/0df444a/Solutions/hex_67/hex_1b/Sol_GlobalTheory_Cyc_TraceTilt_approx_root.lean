-- Prove2me | solution 1 for GlobalTheory.Cyc.TraceTilt.approx_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:05:58.104583+00:00
-- url     : https://prove2.me/submissions/b44dce75-42c4-410b-bec2-35bf6e9bb546

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_1f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjectiveStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumTranslateEq
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsLast
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Theorems.hex_c4.hex_2e.Thm_GlobalTheory_Cyc_TraceTilt_norm_pow_sub_pow_le
import Theorems.hex_3f.hex_36.Thm_GlobalTheory_Cyc_TraceTilt_rel_trace
import Theorems.hex_27.hex_92.Thm_GlobalTheory_Cyc_TraceTilt_norm_root_sub_one_lt
import Theorems.hex_84.hex_aa.Thm_GlobalTheory_Cyc_TraceTilt_exists_near_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_7c.Thm_GlobalTheory_Cyc_DiffSmall_norm_pow_sub_pow_le
import Theorems.hex_66.hex_8f.Thm_GlobalTheory_Cyc_norm_sub_one_le_of_isPrimitiveRoot
import Theorems.hex_41.hex_cd.Thm_GlobalTheory_PowerDifferenceNormInertiaEigenvalues_norm_pow_sub_pow_le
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TraceTilt
theorem _root_.solution (hn : ∀ (g : GQ l) (x : Om l), ‖g x‖ = ‖x‖) (K : FinExt l)
    (L : IntermediateField ℚ_[l] (Om l)) (S : Finset (GQ l)) (hKL : Kinf K ≤ L)
    (hst : ∀ h ∈ Hinf K, ∀ x ∈ L, h x ∈ L) (hS : ∀ s ∈ S, s ∈ Hinf K)
    (hS' : ∀ h ∈ Hinf K, ∃! s, s ∈ S ∧ s⁻¹ * h ∈ L.fixingSubgroup) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ b : Om l, ‖b‖ ≤ 1 → (∀ n ∈ L.fixingSubgroup, n b = b) →
      ∃ c : Om l, (‖c‖ ≤ 1 ∧ ∀ n ∈ L.fixingSubgroup, n c = c) ∧ ‖c ^ l - b‖ ≤ r := by
  have hp : l.Prime := Fact.out
  haveI : NeZero l := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Om l) l
  have hρ := norm_root_sub_one_lt 0 ζ (by simpa using hζ)
  obtain ⟨a, ha, hρa, ha1⟩ := exists_near_one K _ (norm_nonneg _) hρ
  have ha0 : 0 < ‖a‖ := (norm_nonneg _).trans_lt hρa
  have hr1 : ‖ζ - 1‖ / ‖a‖ < 1 := (div_lt_one ha0).2 hρa
  refine ⟨‖ζ - 1‖ / ‖a‖, by positivity, hr1, fun b hb1 hb => ?_⟩
  obtain ⟨β, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b hp.pos
  have hβ1 : ‖β‖ ≤ 1 := by
    rw [norm_pow] at hb1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 hb1
  have hconj : ∀ n ∈ L.fixingSubgroup, ‖n β - β‖ ≤ ‖ζ - 1‖ := by
    intro n hnL
    rcases eq_or_ne β 0 with rfl | h0
    · simp
    have h1 : (n β / β) ^ l = 1 := by
      rw [div_pow, ← map_pow, hb n hnL, div_self (pow_ne_zero _ h0)]
    have h2 := norm_sub_one_le_of_isPrimitiveRoot hp.ne_zero hζ h1
    have e : n β - β = (n β / β - 1) * β := by field_simp
    rw [e, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hβ1).trans h2
  obtain ⟨T, e, hT, he1, hf1, hf2, hle⟩ := rel_trace hn K L S hKL hst hS hS' a ha ha1 β
  have hu0 : 0 < ‖∑ t ∈ T, t e‖ := ha0.trans_le hle
  have hu : (∑ t ∈ T, t e) ≠ 0 := norm_pos_iff.1 hu0
  have hd : ‖(∑ t ∈ T, t (e * β)) / (∑ t ∈ T, t e) - β‖ ≤ ‖ζ - 1‖ / ‖a‖ := by
    have e1 : (∑ t ∈ T, t (e * β)) / (∑ t ∈ T, t e) - β =
        (∑ t ∈ T, t e * (t β - β)) / (∑ t ∈ T, t e) := by
      rw [eq_div_iff hu, sub_mul, div_mul_cancel₀ _ hu, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul]; ring
    rw [e1, norm_div]
    refine div_le_div₀ (norm_nonneg _) ?_ ha0 hle
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun t ht => ?_
    rw [norm_mul, hn]
    exact (mul_le_of_le_one_left (norm_nonneg _) he1).trans (hconj t (hT t ht))
  have hc1 : ‖(∑ t ∈ T, t (e * β)) / (∑ t ∈ T, t e)‖ ≤ 1 := by
    rw [← sub_add_cancel ((∑ t ∈ T, t (e * β)) / (∑ t ∈ T, t e)) β]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hd.trans hr1.le) hβ1)
  refine ⟨_, ⟨hc1, fun n hnL => ?_⟩, (norm_pow_sub_pow_le hc1 hβ1 l).trans hd⟩
  rw [map_div₀, hf1 n hnL, hf2 n hnL]
end GlobalTheory.Cyc.TraceTilt
