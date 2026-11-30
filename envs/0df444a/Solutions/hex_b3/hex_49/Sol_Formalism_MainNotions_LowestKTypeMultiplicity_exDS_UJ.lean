-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.exDS_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:17:56.889369+00:00
-- url     : https://prove2.me/submissions/25a3febf-d85a-4d67-9101-fa2963b0cb6d

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_e2.hex_d7.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_hc_shift
import Theorems.hex_4b.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_int_l1_norm_decrement
import Theorems.hex_53.hex_5a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_int_l1_norm_increment
import Theorems.hex_f1.hex_12.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_add_single_neg
import Theorems.hex_97.hex_0f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_hc_shift_pm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
variable {n : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (D : D7) (h18 : Formalism.MainNotions.OnePlaceEstimates.adm18 D) (h18d : Formalism.MainNotions.OnePlaceEstimates.DualTranslationPrinciple D) (ε : Fin n → Bool) (lam : Fin n → ℝ)
    (hlam : IsHCParam lam) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hσ : IsDS ε lam σ) (R : ℕ) (G : ℝ) (hG : (R : ℝ) < G)
    (hgap : AllGaps lam G) :
    ∀ N : ℕ, N ≤ R → ∀ ν : Fin n → ℤ, nat1 ν = N →
      ∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
        (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')), IsDS ε (lam + fun a => (ν a : ℝ)) σ' := by
  intro N
  induction N with
  | zero =>
    intro _ ν hν
    have h0 : ν = 0 := by
      funext s
      have : (ν s).natAbs = 0 := by
        have h1 : (ν s).natAbs ≤ nat1 ν := Finset.single_le_sum (f := fun s => (ν s).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ s)
        omega
      simpa using this
    refine ⟨H, inferInstance, inferInstance, inferInstance, σ, ?_⟩
    have : (lam + fun a => ((ν a : ℤ) : ℝ)) = lam := by
      funext a; simp [h0]
    rw [this]; exact hσ
  | succ N ih =>
    intro hN ν hν
    have hex : ∃ s, ν s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : nat1 ν = 0 := by
        unfold nat1
        exact Finset.sum_eq_zero fun s _ => by rw [hcon s]; rfl
      omega
    obtain ⟨s, hs⟩ := hex
    have hνR : (nat1 ν : ℝ) < G := by
      rw [hν]
      have : ((N + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hN
      linarith
    have hfin := hc_shift hlam hgap ν hνR
    rcases lt_or_gt_of_ne hs with hneg | hpos
    ·
      have hn1 := int_l1_norm_increment ν s hneg
      have hn : nat1 (ν + Pi.single s 1) = N := by omega
      obtain ⟨H', i1, i2, i3, σ', hσ'⟩ := ih (by omega) _ hn
      have hR' : (nat1 (ν + Pi.single s 1) : ℝ) < G := by
        rw [hn]
        have : ((N + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hN
        push_cast at this
        linarith
      have hpar := hc_shift hlam hgap (ν + Pi.single s 1) hR'
      have hgp' : ∀ t : Fin n, IsHCParam ((lam + fun a => (((ν + Pi.single s 1 : Fin n → ℤ) a : ℤ) : ℝ)) - Pi.single t 1) := by
        intro t
        have := hc_shift_pm hlam hgap (ν + Pi.single s 1) t (-1) (Or.inr rfl) (by
          rw [hn]
          have : ((N + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hN
          push_cast at this
          linarith)
        rw [add_single_neg] at this
        exact this
      obtain ⟨X, hX⟩ := h18d n ε _ H' σ' hpar hσ' hgp'
      have e : (lam + fun a => (((ν + Pi.single s 1 : Fin n → ℤ) a : ℤ) : ℝ)) - Pi.single s 1 = lam + fun a => ((ν a : ℤ) : ℝ) := by
        funext a
        by_cases ha : a = s
        · subst ha; simp; try ring
        · simp [Pi.single_apply, ha]
      have hmem : s ∈ X.Sm := (hX s).2 (by rw [e]; exact hfin)
      refine ⟨X.Hs s, inferInstance, inferInstance, inferInstance, X.σs s, ?_⟩
      have := (X.ds s hmem).2
      rwa [e] at this
    · have hn1 := int_l1_norm_decrement ν s hpos
      have hn : nat1 (ν - Pi.single s 1) = N := by omega
      obtain ⟨H', i1, i2, i3, σ', hσ'⟩ := ih (by omega) _ hn
      have hR' : (nat1 (ν - Pi.single s 1) : ℝ) < G := by
        rw [hn]
        have : ((N + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hN
        push_cast at this
        linarith
      have hpar := hc_shift hlam hgap (ν - Pi.single s 1) hR'
      have hgp' : ∀ t : Fin n, IsHCParam ((lam + fun a => (((ν - Pi.single s 1 : Fin n → ℤ) a : ℤ) : ℝ)) + Pi.single t 1) := by
        intro t
        have := hc_shift_pm hlam hgap (ν - Pi.single s 1) t 1 (Or.inl rfl) (by
          rw [hn]
          have : ((N + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hN
          push_cast at this
          linarith)
        rw [Int.cast_one] at this
        exact this
      obtain ⟨X, hX⟩ := h18 n ε _ H' σ' hpar hσ' hgp'
      have e : (lam + fun a => (((ν - Pi.single s 1 : Fin n → ℤ) a : ℤ) : ℝ)) + Pi.single s 1 = lam + fun a => ((ν a : ℤ) : ℝ) := by
        funext a
        by_cases ha : a = s
        · subst ha; simp; try ring
        · simp [Pi.single_apply, ha]
      have hmem : s ∈ X.Sm := (hX s).2 (by rw [e]; exact hfin)
      refine ⟨X.Hs s, inferInstance, inferInstance, inferInstance, X.σs s, ?_⟩
      have := (X.ds s hmem).2
      rwa [e] at this
end Formalism.MainNotions.LowestKTypeMultiplicity
