-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.theorem_three_of_explicit_and_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:51:40.851044+00:00
-- url     : https://prove2.me/submissions/8e5e3a4a-0adf-42dd-ae6f-7c1243dc329d

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Theorems.hex_c0.hex_c3.Thm_Formalism_MainNotions_StandardLattice_lamAbs_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (C3 : ℝ) (hC : 8192 ≤ C3) (hS : DiscreteSeriesDegreeBoundsOfGap D) (hZ : FormalDegreeComparisonCompactCase D) : RepresentationDimensionGeneral D C3 := by
  intro N ε lam ep0 h0 H _ _ σ w p q hHC hgap he1 he2 hh hDS hw
  by_cases hpq : (Finset.univ.filter (fun a => ε a = true)).card = 0 ∨
      (Finset.univ.filter (fun a => ε a = false)).card = 0
  · obtain ⟨z1, z2⟩ := hZ N ε lam ep0 H σ w hpq hHC he1 he2 hDS hw
    refine ⟨z1, le_trans z2 ?_⟩
    have e : p * q = 0 := by
      rcases hpq with h | h
      · have : p = 0 := by show ((Finset.univ.filter (fun a => ε a = true)).card : ℝ) = 0; rw [h]; simp
        rw [this, zero_mul]
      · have : q = 0 := by show ((Finset.univ.filter (fun a => ε a = false)).card : ℝ) = 0; rw [h]; simp
        rw [this, mul_zero]
    rw [e, Real.rpow_zero, mul_one]
  · rw [not_or] at hpq
    have hp : 1 ≤ p := by
      show (1 : ℝ) ≤ ((Finset.univ.filter (fun a => ε a = true)).card : ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hpq.1
    have hq : 1 ≤ q := by
      show (1 : ℝ) ≤ ((Finset.univ.filter (fun a => ε a = false)).card : ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hpq.2
    have hN : (1 : ℝ) ≤ N := by
      have h1 : (Finset.univ.filter (fun a => ε a = true)).card ≤ N := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun a => ε a = true)
      have h2 : p ≤ N := by
        show ((Finset.univ.filter (fun a => ε a = true)).card : ℝ) ≤ N
        exact_mod_cast h1
      linarith
    have he : 0 < ep0 := lt_of_lt_of_le (Real.exp_pos _) he1
    have hm : 0 ≤ min p q := le_min (by linarith) (by linarith)
    have hl : 0 ≤ Real.log N := Real.log_nonneg hN
    have hyp : 8192 * min p q * (p * q) ^ 3 * Real.log N / ep0 ^ 2 ≤ h0 := by
      refine le_trans ?_ hh
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : 8192 * min p q * (p * q) ^ 3 ≤ C3 * min p q * (p * q) ^ 3 * N := by
        have : 8192 * (min p q * (p * q) ^ 3) ≤ C3 * N * (min p q * (p * q) ^ 3) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 hl
    obtain ⟨s1, s2⟩ := hS N ε lam ep0 h0 H σ w hp hq hHC hgap he1 he2 hyp hDS hw
    refine ⟨s1, le_trans s2 ?_⟩
    have hla := lamAbs_nonneg lam
    have hb : 3 * p * q * lamAbs lam ≤ C3 * p * q * N * lamAbs lam := by
      have h3 : 3 ≤ C3 * N := by nlinarith
      have : 3 * (p * q * lamAbs lam) ≤ C3 * N * (p * q * lamAbs lam) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      nlinarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hb (by positivity)) (by positivity)
end Formalism.MainNotions.StandardLattice
