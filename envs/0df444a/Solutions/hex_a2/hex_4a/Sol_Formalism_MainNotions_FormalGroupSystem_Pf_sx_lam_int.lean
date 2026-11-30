-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_lam_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:59:56.878308+00:00
-- url     : https://prove2.me/submissions/e6080a13-1eae-45bb-a110-90ea86fa0e33

import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
import Definitions.hex_89.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_75.hex_8a.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF altF)
open Formalism.InvariantFactorPaths.G7.LogarithmEquivalence (altR)
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (vp : K') (hvp : vp ^ (p ^ 2 - 1) = (p : K')) (n : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff n (lamF p vp) = (z : K') ∧
      (p : ℤ) ∣ z - ((if n = 1 then 1 else 0) + (if n = p ^ 2 then 1 else 0)) := by
  haveI := charZero_K' p K'
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq : 4 ≤ p ^ 2 := by nlinarith
  have hinj : Function.Injective (fun j : ℕ => (p ^ 2) ^ j) := Nat.pow_right_injective (by omega)
  have hp0 : (p : K') ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq1 : p ^ 2 ≠ 1 := by omega
  simp only [lamF, lgF, PowerSeries.coeff_mk]
  by_cases hn : ∃ j, n = (p ^ 2) ^ j
  · obtain ⟨j, rfl⟩ := hn
    have hjlt : j < (p ^ 2) ^ j + 1 := by
      have := Nat.lt_pow_self (n := j) (show 1 < p ^ 2 by omega)
      omega
    have hsum : (∑ i ∈ range ((p ^ 2) ^ j + 1),
        if (p ^ 2) ^ j = (p ^ 2) ^ i then ((p : K') ^ i)⁻¹ else 0) = ((p : K') ^ j)⁻¹ := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (hinj h).symm
      · intro hj
        exact absurd (Finset.mem_range.2 hjlt) hj
    rw [hsum]
    have key : ∀ m : ℕ, ∃ e : ℕ, vp ^ ((p ^ 2) ^ m - 1) = (p : K') ^ e ∧ m ≤ e ∧
        (m ≤ 1 → e = m) ∧ (2 ≤ m → m + 1 ≤ e) := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp, le_rfl, fun _ => rfl, fun h => by omega⟩
      | succ m ih =>
        obtain ⟨e, he, hme, h1, h2⟩ := ih
        have ha : 1 ≤ (p ^ 2) ^ m := Nat.one_le_pow _ _ (by omega)
        have hexp : (p ^ 2) ^ (m + 1) - 1 = ((p ^ 2) ^ m - 1) * p ^ 2 + (p ^ 2 - 1) := by
          rw [pow_succ]
          have : 1 ≤ (p ^ 2) ^ m * p ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
          zify [ha, this, show 1 ≤ p ^ 2 by omega]
          ring
        have hm4 : e * 4 ≤ e * p ^ 2 := Nat.mul_le_mul_left _ hq
        refine ⟨e * p ^ 2 + 1, ?_, ?_, ?_, ?_⟩
        · rw [hexp, pow_add, pow_mul, he, hvp, ← pow_mul, ← pow_succ]
        · omega
        · intro hm
          have hm0 : m = 0 := by omega
          subst hm0
          have he0 := h1 (by omega)
          subst he0
          simp
        · intro hm
          omega
    obtain ⟨e, he, hje, h1, h2⟩ := key j
    refine ⟨(p : ℤ) ^ (e - j), ?_, ?_⟩
    · rw [he]
      push_cast
      have hpe : (p : K') ^ e = (p : K') ^ (e - j) * (p : K') ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hje]
      rw [hpe, mul_inv_cancel_right₀ (pow_ne_zero _ hp0)]
    · rcases Nat.lt_or_ge j 2 with hj | hj
      · interval_cases j
        · obtain rfl := h1 (by norm_num)
          simp [hq1, Ne.symm hq1, hp.out.ne_one]
        · obtain rfl := h1 (by norm_num)
          simp [hq1, Ne.symm hq1, hp.out.ne_one]
      · have hn1 : (p ^ 2) ^ j ≠ 1 := fun h => by
          have := hinj (show (p ^ 2) ^ j = (p ^ 2) ^ 0 by rw [h, pow_zero])
          omega
        have hnq : (p ^ 2) ^ j ≠ p ^ 2 := fun h => by
          have := hinj (show (p ^ 2) ^ j = (p ^ 2) ^ 1 by rw [h, pow_one])
          omega
        rw [if_neg hn1, if_neg hnq]
        simp only [add_zero, sub_zero]
        exact dvd_pow_self _ (by omega)
  · have hsum : (∑ i ∈ range (n + 1), if n = (p ^ 2) ^ i then ((p : K') ^ i)⁻¹ else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg fun h => hn ⟨i, h⟩
    rw [hsum, mul_zero]
    have hn1 : n ≠ 1 := fun h => hn ⟨0, by simp [h]⟩
    have hnq : n ≠ p ^ 2 := fun h => hn ⟨1, by simp [h]⟩
    exact ⟨0, by simp, by simp [hn1, hnq]⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
