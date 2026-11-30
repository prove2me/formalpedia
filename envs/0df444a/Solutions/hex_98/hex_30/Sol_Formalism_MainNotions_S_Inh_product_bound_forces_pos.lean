-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.product_bound_forces_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:12:26.720636+00:00
-- url     : https://prove2.me/submissions/ac6b6d0f-29da-4d91-960e-ba3d2926970f

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
import Theorems.hex_81.hex_b1.Thm_Formalism_MainNotions_S_Inh_tau_index_set_nonempty
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f2.hex_ba.Thm_Formalism_MainNotions_S_Inh_amp_lamSH_strictAnti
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
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 C : ℝ)
    (h : ProdBound D large₂ C' Cl Cg cb Cu cT CT C0 0 C) (hy : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) : 0 < C := by
  obtain ⟨τ⟩ := tau_index_set_nonempty D
  have hk := D.R.m_add_three_le_k
  have hA : StrictAnti (lamD D τ) := Formalism.MainNotions.S.Inh.amp_lamSH_strictAnti D.R (D.hc τ)
  have h0d : l1dist (lamD D τ) (lamD D τ) = 0 := by
    simp only [l1dist, sub_self, abs_zero, Finset.sum_const_zero]
  obtain ⟨-, hup⟩ := h hy τ (lamD D τ) (by rw [h0d]; norm_num) 0
  have hfac : ∀ s' ∈ (Finset.univ.erase (0 : Fin (2 * D.R.rS + D.R.k + 1))),
      1 < (lamD D τ 0 + 1 - lamD D τ s') / (lamD D τ 0 - lamD D τ s') := by
    intro s' hs'
    have hne := (Finset.mem_erase.mp hs').1
    have hlt : (0 : Fin (2 * D.R.rS + D.R.k + 1)) < s' := by
      rw [Fin.lt_iff_val_lt_val, Fin.val_zero]
      exact Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext (by rw [h0, Fin.val_zero])))
    have hμ := hA hlt
    rw [one_lt_div (sub_pos.mpr hμ)]
    linarith
  have hlast : Fin.last (2 * D.R.rS + D.R.k) ∈
      (Finset.univ.erase (0 : Fin (2 * D.R.rS + D.R.k + 1))) := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    have h1 := congrArg Fin.val h0
    rw [Fin.val_last, Fin.val_zero] at h1
    omega
  have hrest : 1 ≤ ∏ s' ∈ (Finset.univ.erase (0 : Fin (2 * D.R.rS + D.R.k + 1))).erase
      (Fin.last (2 * D.R.rS + D.R.k)),
      (lamD D τ 0 + 1 - lamD D τ s') / (lamD D τ 0 - lamD D τ s') := by
    have := Finset.prod_le_prod
      (s := (Finset.univ.erase (0 : Fin (2 * D.R.rS + D.R.k + 1))).erase (Fin.last (2 * D.R.rS + D.R.k)))
      (f := fun _ => (1 : ℝ))
      (g := fun s' => (lamD D τ 0 + 1 - lamD D τ s') / (lamD D τ 0 - lamD D τ s'))
      (fun _ _ => zero_le_one) (fun s' hs' => (hfac s' (Finset.mem_of_mem_erase hs')).le)
    simp only [Finset.prod_const_one] at this
    exact this
  have hprod : 1 < ∏ s' ∈ Finset.univ.erase (0 : Fin (2 * D.R.rS + D.R.k + 1)),
      (lamD D τ 0 + 1 - lamD D τ s') / (lamD D τ 0 - lamD D τ s') := by
    have h1 := hfac _ hlast
    calc (1 : ℝ) < ((lamD D τ 0 + 1 - lamD D τ (Fin.last (2 * D.R.rS + D.R.k))) /
          (lamD D τ 0 - lamD D τ (Fin.last (2 * D.R.rS + D.R.k)))) * 1 := by rw [mul_one]; exact h1
      _ ≤ ((lamD D τ 0 + 1 - lamD D τ (Fin.last (2 * D.R.rS + D.R.k))) /
          (lamD D τ 0 - lamD D τ (Fin.last (2 * D.R.rS + D.R.k)))) *
          ∏ s' ∈ (Finset.univ.erase (0 : Fin (2 * D.R.rS + D.R.k + 1))).erase
            (Fin.last (2 * D.R.rS + D.R.k)),
            (lamD D τ 0 + 1 - lamD D τ s') / (lamD D τ 0 - lamD D τ s') :=
          mul_le_mul_of_nonneg_left hrest (by linarith)
      _ = _ := Finset.mul_prod_erase _
          (fun s' => (lamD D τ 0 + 1 - lamD D τ s') / (lamD D τ 0 - lamD D τ s')) hlast
  by_contra hC
  push_neg at hC
  have hr1 : (D.R.r : ℝ) ^ C ≤ 1 := by
    rcases Nat.eq_zero_or_pos D.R.r with h0 | hpos
    · rw [h0, Nat.cast_zero]
      first
      | exact Real.zero_rpow_le_one C
      | (rcases eq_or_ne C 0 with hc0 | hc0
         · rw [hc0, Real.rpow_zero]
         · rw [Real.zero_rpow hc0]; norm_num)
    · exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hpos) hC
  exact absurd (lt_of_lt_of_le hprod (le_trans hup hr1)) (lt_irrefl 1)
end Formalism.MainNotions.S.Inh
