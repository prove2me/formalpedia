-- Prove2me | solution 1 for GlobalTheory.ThLift.mem_Gam_of_mem_gamma1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:18:01.554542+00:00
-- url     : https://prove2.me/submissions/4592bb28-446d-4251-a50f-d4eb325f2f78

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
import Theorems.hex_a3.hex_dd.Thm_GlobalTheory_ThLift_cast_of_dvd
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution : ∀ (N l n : ℕ), 1 ≤ n → ∀ γ ∈ CongruenceSubgroup.Gamma1 (N * l ^ n),
    γ ∈ Gam N l ∧ ((en γ 0 0 : ℤ) : ZMod (l ^ n)) = 1 ∧ ((en γ 1 0 : ℤ) : ZMod (l ^ n)) = 0 := by
  intro N l n hn γ h
  rw [CongruenceSubgroup.Gamma1_mem] at h
  have d1 : N ∣ N * l ^ n := dvd_mul_right _ _
  have d2 : l ^ n ∣ N * l ^ n := dvd_mul_left _ _
  have d3 : l ∣ N * l ^ n := (dvd_pow_self l (by omega)).trans d2
  refine ⟨Subgroup.mem_inf.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem]
    exact ⟨by simpa using cast_of_dvd d1 _ 1 (by simpa using h.1),
      by simpa using cast_of_dvd d1 _ 1 (by simpa using h.2.1),
      by simpa using cast_of_dvd d1 _ 0 (by simpa using h.2.2)⟩
  · rw [CongruenceSubgroup.Gamma0_mem]
    simpa using cast_of_dvd d3 _ 0 (by simpa using h.2.2)
  · simpa [en] using cast_of_dvd d2 _ 1 (by simpa using h.1)
  · simpa [en] using cast_of_dvd d2 _ 0 (by simpa using h.2.2)
end GlobalTheory.ThLift
