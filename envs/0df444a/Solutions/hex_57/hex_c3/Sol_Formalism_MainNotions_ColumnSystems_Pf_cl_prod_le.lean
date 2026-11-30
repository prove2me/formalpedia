-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cl_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:32.875457+00:00
-- url     : https://prove2.me/submissions/71661529-e7d9-4d76-9a6f-99c5d72e53eb

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {α τ : Type*} (P : α → Prop) [DecidablePred P] (w : α → ℚ) (hw : ∀ a, P a → 0 < w a) (J : ℕ) (c : ℕ → ℚ)
    (hc : ∀ n, 0 < c n) (G : τ → ℚ) (hG0 : ∀ t, 0 ≤ G t) (hGfin : (Function.support G).Finite) (Ψ : α × ℕ → τ)
    (hinj : Set.InjOn Ψ {t | P t.1 ∧ t.2 ≤ J}) (hval : ∀ t : α × ℕ, P t.1 → t.2 ≤ J → G (Ψ t) = w t.1 * c t.2) :
    (∑ᶠ a, if P a then w a else 0) * ∑ jp ∈ range (J + 1), c jp ≤ ∑ᶠ t, G t := by
  classical
  by_cases hS : (Function.support fun a => if P a then w a else 0).Finite
  · obtain ⟨S, hSe⟩ : ∃ S : Finset α, (S : Set α) = Function.support fun a => if P a then w a else 0 :=
      ⟨hS.toFinset, hS.coe_toFinset⟩
    obtain ⟨T, hTe⟩ : ∃ T : Finset τ, (T : Set τ) = Function.support G := ⟨hGfin.toFinset, hGfin.coe_toFinset⟩
    have hmemS : ∀ a, a ∈ S ↔ P a := by
      intro a
      rw [← Finset.mem_coe, hSe, Function.mem_support]
      constructor
      · intro h; by_contra hp; exact h (if_neg hp)
      · intro hp; rw [if_pos hp]; exact (hw a hp).ne'
    have mem : ∀ x : α × ℕ, x ∈ S ×ˢ range (J + 1) → P x.1 ∧ x.2 ≤ J := by
      intro x hx
      rw [Finset.mem_product, Finset.mem_range] at hx
      exact ⟨(hmemS _).mp hx.1, by omega⟩
    rw [finsum_eq_sum_of_support_subset _ hSe.symm.subset, finsum_eq_sum_of_support_subset _ hTe.symm.subset,
      Finset.sum_mul_sum]
    have himg : ∑ t ∈ (S ×ˢ range (J + 1)).image Ψ, G t =
        ∑ a ∈ S, ∑ jj ∈ range (J + 1), (if P a then w a else 0) * c jj := by
      rw [Finset.sum_image (by
          intro x hx y hy hxy
          exact hinj (mem x (by simpa using hx)) (mem y (by simpa using hy)) hxy),
        Finset.sum_product]
      refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun jj hj => ?_))
      have hp := (hmemS a).mp ha
      have hjj : jj ≤ J := by have := Finset.mem_range.mp hj; omega
      rw [if_pos hp, hval (a, jj) hp hjj]
    rw [← himg]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      rw [← Finset.mem_coe, hTe, Function.mem_support]
      obtain ⟨hp, hj⟩ := mem x hx
      rw [hval x hp hj]
      exact (mul_pos (hw _ hp) (hc _)).ne'
    · intro t _ _; exact hG0 t
  · rw [finsum_of_infinite_support hS, zero_mul]
    exact finsum_nonneg hG0
end Formalism.MainNotions.ColumnSystems.Pf
