-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rho_inf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:06:42.114934+00:00
-- url     : https://prove2.me/submissions/a5e84f85-ece3-4502-ad71-0fbd239e942b

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_b4.hex_55.Thm_Formalism_MainNotions_flipOneThree_Pf_RhoL_zero
import Theorems.hex_d0.hex_b5.Thm_Formalism_MainNotions_flipOneThree_Pf_dL_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (t c : ℕ) (D : ℝ) :
    RhoL R lam0 t c D ((1 - sInf {κ : ℝ | 0 ≤ κ ∧ RhoL R lam0 t c D ((1 - κ) * dL R lam0)}) * dL R lam0) := by
  set S : Set ℝ := {κ : ℝ | 0 ≤ κ ∧ RhoL R lam0 t c D ((1 - κ) * dL R lam0)} with hS
  have h1 : (1 : ℝ) ∈ S := ⟨zero_le_one, by
    rw [sub_self, zero_mul]; exact RhoL_zero R lam0 t c D le_rfl⟩
  rcases (dL_nonneg R lam0).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact RhoL_zero R lam0 t c D le_rfl
  set Xs := (1 - sInf S) * dL R lam0 with hXs
  intro e he
  by_cases hle : Xs ≤ 0
  · exact ⟨0, by simpa using hle, Or.inl rfl⟩
  push_neg at hle
  have hceil : (⌈Xs⌉₊ : ℝ) - 1 < Xs := by linarith [Nat.ceil_lt_add_one hle.le]
  have hδ : 0 < (Xs - ((⌈Xs⌉₊ : ℝ) - 1)) / dL R lam0 := div_pos (sub_pos.mpr hceil) hpos
  obtain ⟨κ, hκS, hκlt⟩ := exists_lt_of_csInf_lt ⟨1, h1⟩
    (lt_add_of_pos_right (sInf S) hδ)
  obtain ⟨n, hn, hf⟩ := hκS.2 e he
  refine ⟨n, ?_, hf⟩
  have h2 : κ * dL R lam0 < sInf S * dL R lam0 + (Xs - ((⌈Xs⌉₊ : ℝ) - 1)) := by
    have := mul_lt_mul_of_pos_right hκlt hpos
    rwa [add_mul, div_mul_cancel₀ _ hpos.ne'] at this
  have h3 : (⌈Xs⌉₊ : ℝ) < (n : ℝ) + 1 := by
    have : (1 - κ) * dL R lam0 = dL R lam0 - κ * dL R lam0 := by ring
    have : Xs = dL R lam0 - sInf S * dL R lam0 := by rw [hXs]; ring
    linarith
  have h4 : ⌈Xs⌉₊ < n + 1 := by exact_mod_cast h3
  calc Xs ≤ (⌈Xs⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ n := by exact_mod_cast (by omega : ⌈Xs⌉₊ ≤ n)
end Formalism.MainNotions.flipOneThree.Pf
