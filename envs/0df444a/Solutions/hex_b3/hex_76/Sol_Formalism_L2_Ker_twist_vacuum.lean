-- Prove2me | solution 1 for Formalism.L2.Ker.twist_vacuum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:09.655946+00:00
-- url     : https://prove2.me/submissions/9f6f05e1-b5b1-45ce-b30c-afe48ad125bc

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_db.hex_82.Thm_Formalism_L2_Ker_char_sum_zero
import Theorems.hex_d1.hex_0d.Thm_Formalism_L2_Ker_brk_add_right
import Theorems.hex_ad.hex_1c.Thm_Formalism_L2_Ker_brk_one_of_int
import Theorems.hex_22.hex_09.Thm_Formalism_L2_Ker_int_of_brk_one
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
import Theorems.hex_e8.hex_6e.Thm_Formalism_L2_Th1_H_Inv_sum_reps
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
theorem _root_.solution : XiVacuum := by
  intro V _ _ H α A B Λ hyp SA SB hSA hSB vol hvol θ hθ z
  obtain ⟨hH, -, hB, -, -, hΛ, -, -, -, h5⟩ := hyp
  have hΛint := (semicharacterBasic V H hH Λ α hΛ).2.2
  have hBint := (semicharacterBasic V H hH B α hB).2.2
  have hcardA : (SA.card : ℂ) ≠ 0 := by
    obtain ⟨x, hx, -⟩ := hSA.2.2 0 (AddSubgroup.zero_mem _)
    exact_mod_cast (Finset.card_pos.2 ⟨x, hx⟩).ne'
  have hs : ((Real.sqrt vol : ℝ) : ℂ) * ((Real.sqrt vol : ℝ) : ℂ) = ((vol : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt hvol.le
  have hs0 : ((Real.sqrt vol : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hvol).ne'
  have hout : ∀ y ∈ SB, y ∉ Λ → hatS H vol SA (fun _ => ((Real.sqrt vol : ℝ) : ℂ)⁻¹) y * α y * opU H y θ z = 0 := by
    intro y hy hyΛ
    have hz : ∑ t ∈ SA, (brk H y t)⁻¹ = 0 := by
      by_contra hne0
      apply hyΛ
      apply h5 y (hSB.1 y hy)
      intro a haA haΛ
      by_contra hno
      refine hne0 (char_sum_zero hSA (fun t => (brk H y t)⁻¹) ?_ ?_ (x₀ := a) ⟨haΛ, haA⟩ ?_)
      · intro u v; simp only [brk_add_right, mul_inv]
      · intro m _ hmB
        rw [brk_one_of_int H (hBint hmB y (hSB.1 y hy))]; simp
      · intro h1
        apply hno
        apply int_of_brk_one H
        exact inv_eq_one.1 h1
    simp only [hatS, ← Finset.mul_sum, hz, mul_zero, zero_mul]
  obtain ⟨y0, hy0, hy0Λ, hsum⟩ := Inv.sum_reps hSB
    (fun y => hatS H vol SA (fun _ => ((Real.sqrt vol : ℝ) : ℂ)⁻¹) y * α y * opU H y θ z) hout
  show ∑ y ∈ SB, hatS H vol SA (fun _ => ((Real.sqrt vol : ℝ) : ℂ)⁻¹) y * α y * opU H y θ z = θ z
  rw [hsum]
  have hone : ∑ t ∈ SA, ((Real.sqrt vol : ℝ) : ℂ)⁻¹ * (brk H y0 t)⁻¹ = ((Real.sqrt vol : ℝ) : ℂ)⁻¹ * (SA.card : ℂ) := by
    rw [Finset.sum_congr rfl fun t ht => by rw [brk_one_of_int H (hΛint (hSA.1 t ht).1 y0 hy0Λ), inv_one, mul_one]]
    simp [mul_comm]
  have hhat : hatS H vol SA (fun _ => ((Real.sqrt vol : ℝ) : ℂ)⁻¹) y0 = 1 := by
    simp only [hatS, hone]
    rw [← hs]; field_simp
  rw [hhat, one_mul]
  exact hθ y0 hy0Λ z
end Formalism.L2.Ker
