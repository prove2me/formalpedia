-- Prove2me | solution 1 for GlobalTheory.PDA.fil_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:16:43.376756+00:00
-- url     : https://prove2.me/submissions/64617f9f-8dcf-4bc2-b57e-79fc1e62f166

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_15.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilProperties
import Theorems.hex_ea.hex_78.Thm_GlobalTheory_PDA_map_fil_le
import Theorems.hex_e7.hex_f2.Thm_GlobalTheory_Cris_ExpBij_dpFil_anti
import Theorems.hex_ee.hex_23.Thm_GlobalTheory_Cris_ExpBij_dpow_mem_dpFil
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_Cris_ExpBij_mul_mem_dpFil
import Theorems.hex_35.hex_62.Thm_GlobalTheory_PDA_fil_one_eq
import Theorems.hex_06.hex_70.Thm_GlobalTheory_PDA_fil_zero_eq_top
import Theorems.hex_d6.hex_f0.Thm_GlobalTheory_PDA_isDPNilpotent_iff_exists_isLevel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open GlobalTheory GlobalTheory.PDA
namespace GlobalTheory.PDA
theorem _root_.solution : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J), fil δ 0 = ⊤ ∧ fil δ 1 = J ∧ (∀ m n, m ≤ n → fil δ n ≤ fil δ m) ∧ (∀ m n, fil δ m * fil δ n ≤ fil δ (m + n)) ∧ (∀ n, ∀ x ∈ J, δ.dpow n x ∈ fil δ n) ∧ (IsNilDP δ ↔ ∃ N, IsLev δ N) ∧ ∀ (C : Type) [CommRing C] (J' : Ideal C) (δ' : DividedPowers J') (f : B →+* C), IsDPMorphism δ δ' f → ∀ N, (fil δ N).map f ≤ fil δ' N := by
  intro B _ J δ
  refine ⟨fil_zero_eq_top δ, fil_one_eq δ, fun m n h ↦ GlobalTheory.Cris.ExpBij.dpFil_anti δ h, fun m n ↦ ?_,
    fun n x hx ↦ GlobalTheory.Cris.ExpBij.dpow_mem_dpFil δ hx n, isDPNilpotent_iff_exists_isLevel δ,
    fun C _ J' δ' f hf N ↦ map_fil_le δ δ' f hf N⟩
  rw [Ideal.mul_le]
  exact fun a ha b hb ↦ GlobalTheory.Cris.ExpBij.mul_mem_dpFil δ ha hb
end GlobalTheory.PDA
