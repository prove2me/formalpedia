-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.rem_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:18.456238+00:00
-- url     : https://prove2.me/submissions/503109aa-7069-479f-85c0-be21f90b7f9c

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_20.hex_1d.Thm_Formalism_KernelCokernelLengths_length_theorems_all_hold
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution (l : ℕ) (hl : 1 ≤ l) (π₀ : R) (y M η c : ℕ) (hc : c + η + M ≤ l * y) :
    (π₀ * (π₀ + (l : R)) ^ (l - 1)) ^ y ∈
      Ideal.span {(l : R) ^ c, π₀ ^ M * (π₀ + (l : R)) ^ η} := by
  have hQ := Formalism.KernelCokernelLengths.length_theorems_all_hold.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set q : R := π₀ + ((k + 1 : ℕ) : R) with hq
  have hc' : c + η + M ≤ k * y + y := by
    have : (k + 1) * y = k * y + y := by ring
    omega
  rw [mul_pow, ← pow_mul]
  by_cases hM : M ≤ y
  · by_cases hη : η ≤ k * y
    ·
      refine Ideal.mem_span_pair.2 ⟨0, π₀ ^ (y - M) * q ^ (k * y - η), ?_⟩
      have e1 : π₀ ^ y = π₀ ^ (y - M) * π₀ ^ M := by rw [← pow_add]; congr 1; omega
      have e2 : q ^ (k * y) = q ^ (k * y - η) * q ^ η := by rw [← pow_add]; congr 1; omega
      rw [e1, e2]; ring
    ·
      have h := hQ R q (-((k + 1 : ℕ) : R)) (η - k * y) (y - M - (η - k * y) + 1)
      have e0 : q + -((k + 1 : ℕ) : R) = π₀ := by rw [hq]; ring
      have e1 : η - k * y + (y - M - (η - k * y) + 1) - 1 = y - M := by omega
      rw [e0, e1] at h
      obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.1 h
      have e2 : π₀ ^ y = π₀ ^ (y - M) * π₀ ^ M := by rw [← pow_add]; congr 1; omega
      have e3 : q ^ η = q ^ (η - k * y) * q ^ (k * y) := by rw [← pow_add]; congr 1; omega
      obtain ⟨j, hj⟩ : ∃ j, y - M - (η - k * y) + 1 = c + j :=
        ⟨y - M - (η - k * y) + 1 - c, by omega⟩
      refine Ideal.mem_span_pair.2
        ⟨s * (-1) ^ (c + j) * ((k + 1 : ℕ) : R) ^ j * π₀ ^ M * q ^ (k * y), r, ?_⟩
      rw [e2, ← hrs, e3, hj, neg_pow ((k + 1 : ℕ) : R) (c + j), pow_add ((k + 1 : ℕ) : R) c j]
      ring
  ·
    have h := hQ R π₀ ((k + 1 : ℕ) : R) (M - y) (k * y - η - (M - y) + 1)
    have e1 : M - y + (k * y - η - (M - y) + 1) - 1 = k * y - η := by omega
    rw [e1, ← hq] at h
    obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.1 h
    have e2 : π₀ ^ M = π₀ ^ (M - y) * π₀ ^ y := by rw [← pow_add]; congr 1; omega
    have e3 : q ^ (k * y) = q ^ (k * y - η) * q ^ η := by rw [← pow_add]; congr 1; omega
    obtain ⟨j, hj⟩ : ∃ j, k * y - η - (M - y) + 1 = c + j :=
      ⟨k * y - η - (M - y) + 1 - c, by omega⟩
    refine Ideal.mem_span_pair.2 ⟨s * ((k + 1 : ℕ) : R) ^ j * π₀ ^ y * q ^ η, r, ?_⟩
    rw [e3, ← hrs, e2, hj, pow_add ((k + 1 : ℕ) : R) c j]
    ring
end Formalism.MainNotions.CrystallineLiftingInputs
