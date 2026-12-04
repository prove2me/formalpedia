-- Prove2me | solution 1 for Formalism.L2.Ker.twist_injective_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:31:56.679495+00:00
-- url     : https://prove2.me/submissions/ecae8dbf-cc2a-472d-88a0-89f693ce671b

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_db.hex_82.Thm_Formalism_L2_Ker_char_sum_zero
import Theorems.hex_07.hex_28.Thm_Formalism_L2_Ker_brk_ne_zero
import Theorems.hex_b8.hex_8b.Thm_Formalism_L2_Ker_brk_add_left
import Theorems.hex_9f.hex_2e.Thm_Formalism_L2_Ker_brk_sub_right
import Theorems.hex_ad.hex_1c.Thm_Formalism_L2_Ker_brk_one_of_int
import Theorems.hex_22.hex_09.Thm_Formalism_L2_Ker_int_of_brk_one
import Theorems.hex_07.hex_6a.Thm_Formalism_L2_Ker_twist_projection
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
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker
theorem _root_.solution : XiInjective := by
  intro V _ _ H α A B Λ hyp SA SB hSA hSB vol hvol θ hθ hθ0 Φ hΦ hzero t ht
  have hproj := twist_projection V H α A B Λ hyp SA SB hSA hSB vol θ hθ Φ
  obtain ⟨hH, -, hB, -, sdB, hΛ, -, -, -, -⟩ := hyp
  have hΛint := (semicharacterBasic V H hH Λ α hΛ).2.2
  have hcardA : (SA.card : ℂ) ≠ 0 := by
    obtain ⟨x, hx, -⟩ := hSA.2.2 0 (AddSubgroup.zero_mem _)
    exact_mod_cast (Finset.card_pos.2 ⟨x, hx⟩).ne'
  have hcardB : (SB.card : ℂ) ≠ 0 := by
    obtain ⟨x, hx, -⟩ := hSB.2.2 0 (AddSubgroup.zero_mem _)
    exact_mod_cast (Finset.card_pos.2 ⟨x, hx⟩).ne'
  have hfun : xiS H α vol SA SB Φ θ = fun _ => 0 := funext hzero
  obtain ⟨w, hw⟩ : ∃ w, θ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hθ0 (funext hcon)

  have hhat : ∀ y ∈ SB, hatS H vol SA Φ y = 0 := by
    intro y hy
    have h1 := hproj y hy (w - y)
    rw [hfun] at h1
    simp only [opU, zero_mul, mul_zero, Finset.sum_const_zero, sub_add_cancel] at h1
    have hα : α y ≠ 0 := by
      rcases hB.1 y (hSB.1 y hy) with h | h <;> rw [h] <;> norm_num
    have h2 := h1.symm
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hcardA
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact h5
        · exact absurd h5 hα
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact absurd h5 hw
        · exact absurd h5 (Complex.exp_ne_zero _)
  have hsq : ((Real.sqrt vol : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hvol).ne'
  have hvolc : ((vol : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hvol.ne'
  have hS : ∀ y ∈ SB, ∑ s ∈ SA, Φ s * (brk H y s)⁻¹ = 0 := by
    intro y hy
    have h1 := hhat y hy
    simp only [hatS] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero hsq)
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (div_ne_zero hvolc hcardA)
      · exact h3

  have hSA0 : ∀ t₀ ∈ SA, Φ t₀ = 0 := by
    intro t₀ ht₀
    have h1 : ∑ y ∈ SB, brk H y t₀ * ∑ s ∈ SA, Φ s * (brk H y s)⁻¹ = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [hS y hy, mul_zero]
    simp only [Finset.mul_sum] at h1
    rw [Finset.sum_comm] at h1
    have h2 : ∀ s ∈ SA, ∑ y ∈ SB, brk H y t₀ * (Φ s * (brk H y s)⁻¹) = Φ s * ∑ y ∈ SB, brk H y t₀ * (brk H y s)⁻¹ := by
      intro s _
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl h2, Finset.sum_eq_single t₀] at h1
    · have h3 : ∑ y ∈ SB, brk H y t₀ * (brk H y t₀)⁻¹ = (SB.card : ℂ) := by
        rw [Finset.sum_congr rfl fun y _ => mul_inv_cancel₀ (brk_ne_zero H y t₀)]; simp
      rw [h3] at h1
      exact (mul_eq_zero.1 h1).resolve_right hcardB
    · intro s hs hne
      have hz : ∑ y ∈ SB, brk H y t₀ * (brk H y s)⁻¹ = 0 := by
        by_contra hne0
        apply hne
        apply hSA.2.1 s hs t₀ ht₀
        have hmem : t₀ - s ∈ dualLat H B := by
          intro y hyB
          by_contra hno
          refine hne0 (char_sum_zero hSB (fun y => brk H y t₀ * (brk H y s)⁻¹) ?_ ?_ (x₀ := y) hyB ?_)
          · intro u v; simp only [brk_add_left, mul_inv]; ring
          · intro m _ hmΛ
            rw [brk_one_of_int H (hΛint (hSA.1 t₀ ht₀).1 m hmΛ), brk_one_of_int H (hΛint (hSA.1 s hs).1 m hmΛ)]; simp
          · intro h1
            apply hno
            apply int_of_brk_one H
            rw [brk_sub_right]; exact h1
        rw [sdB] at hmem
        have : s - t₀ = -(t₀ - s) := by abel
        rw [this]; exact B.neg_mem hmem
      rw [hz, mul_zero]
    · intro h; exact absurd ht₀ h
  obtain ⟨x, hx, hd⟩ := hSA.2.2 t ht
  have h1 : Φ t = Φ (x + (t - x)) := by congr 1; abel
  rw [h1, hΦ x (hSA.1 x hx).2 (t - x) (A.sub_mem ht.2 (hSA.1 x hx).2) hd]
  exact hSA0 x hx
end Formalism.L2.Ker
