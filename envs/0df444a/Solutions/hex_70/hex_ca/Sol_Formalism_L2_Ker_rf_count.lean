-- Prove2me | solution 1 for Formalism.L2.Ker.rf_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:03:03.531046+00:00
-- url     : https://prove2.me/submissions/aa021d8f-7535-4ec9-a5b9-a88d1d066be4

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_7b.hex_c4.Thm_Formalism_L2_Ker_rf_sum_ind
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_cc.hex_3d.Thm_Formalism_L2_Ker_sum_reps_shift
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker
theorem _root_.solution (A B A₁ B₁ Λ : AddSubgroup V) (hF6 : B ⊓ (Λ ⊓ A) ≤ B₁) (h4 : Λ ⊓ A ≤ A₁)
    (h5 : ∀ r ∈ Λ ⊓ A₁, ∃ u ∈ Λ ⊓ A, u - r ∈ B₁) (SA SA₁ : Finset V) (hSA : IsReps B (Λ ⊓ A) SA) (hSA₁ : IsReps B₁ (Λ ⊓ A₁) SA₁) :
    (SA.card : ℂ) = (SA₁.card : ℂ) * ((open Classical in SA.filter (· ∈ B₁)).card : ℂ) := by
  classical
  have hu : ∀ r ∈ SA₁, ∃ u ∈ Λ ⊓ A, u - r ∈ B₁ := fun r hr => h5 r (hSA₁.1 r hr)
  choose! u hu1 hu2 using hu
  have hinv : ∀ x ∈ Λ ⊓ A, ∀ m ∈ Λ ⊓ A, m ∈ B → indL B₁ (x + m) = indL B₁ x := by
    intro x _ m hm hmB
    have hm1 : m ∈ B₁ := hF6 ⟨hmB, hm⟩
    unfold indL
    by_cases hx : x ∈ B₁
    · rw [if_pos hx, if_pos (B₁.add_mem hx hm1)]
    · rw [if_neg hx, if_neg]
      intro h
      apply hx
      have : x = x + m - m := by abel
      rw [this]; exact B₁.sub_mem h hm1
  have hrow : ∀ t ∈ SA, ∑ r ∈ SA₁, indL B₁ (-u r + t) = 1 := by
    intro t ht
    obtain ⟨r₀, hr₀, hd⟩ := hSA₁.2.2 t ⟨(hSA.1 t ht).1, h4 (hSA.1 t ht)⟩
    rw [Finset.sum_eq_single r₀]
    · have : -u r₀ + t = (t - r₀) - (u r₀ - r₀) := by abel
      rw [this]; unfold indL; rw [if_pos (B₁.sub_mem hd (hu2 r₀ hr₀))]
    · intro r hr hne
      unfold indL
      rw [if_neg]
      intro h
      apply hne
      apply hSA₁.2.1 r hr r₀ hr₀
      have : r - r₀ = (t - r₀) - (-u r + t) - (u r - r) := by abel
      rw [this]; exact B₁.sub_mem (B₁.sub_mem hd h) (hu2 r hr)
    · intro h; exact absurd hr₀ h
  have hcol : ∀ r ∈ SA₁, ∑ t ∈ SA, indL B₁ (-u r + t) = ((SA.filter (· ∈ B₁)).card : ℂ) := by
    intro r hr
    rw [sum_reps_shift hSA (indL B₁) hinv ((Λ ⊓ A).neg_mem (hu1 r hr))]
    have := rf_sum_ind B₁ SA (fun _ => (1 : ℂ))
    simp only [mul_one] at this
    rw [this]; simp
  calc (SA.card : ℂ) = ∑ t ∈ SA, (1 : ℂ) := by simp
    _ = ∑ t ∈ SA, ∑ r ∈ SA₁, indL B₁ (-u r + t) := Finset.sum_congr rfl fun t ht => (hrow t ht).symm
    _ = ∑ r ∈ SA₁, ∑ t ∈ SA, indL B₁ (-u r + t) := Finset.sum_comm
    _ = ∑ r ∈ SA₁, ((SA.filter (· ∈ B₁)).card : ℂ) := Finset.sum_congr rfl hcol
    _ = _ := by simp
end Formalism.L2.Ker
