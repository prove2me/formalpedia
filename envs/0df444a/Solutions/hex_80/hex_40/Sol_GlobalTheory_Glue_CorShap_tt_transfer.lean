-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.tt_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:52:28.532655+00:00
-- url     : https://prove2.me/submissions/108cc1c2-bb15-49c1-b465-3b1b4d8707e6

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_96.hex_22.Thm_GlobalTheory_Glue_CorShap_lc_exists
import Theorems.hex_c1.hex_93.Thm_GlobalTheory_Glue_CorShap_lc_mul
import Theorems.hex_56.hex_d7.Thm_GlobalTheory_Glue_CorShap_lc_one
import Theorems.hex_6b.hex_22.Thm_GlobalTheory_Glue_CorShap_fix_le
import Theorems.hex_1d.hex_42.Thm_GlobalTheory_Glue_CorShap_fix_pow
import Theorems.hex_99.hex_fc.Thm_GlobalTheory_Glue_CorShap_tt_mul
import Theorems.hex_d2.hex_05.Thm_GlobalTheory_Glue_CorShap_tt_pow
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
variable {ε : Ω →+* ℂ} {p : ℕ} [Fact p.Prime] {L n : ℕ}
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution (hL : 1 ≤ L) (hnL : n ≤ L) (g s : Ω ≃ₐ[ℚ] Ω) (N j : ℕ) (ta tb : ZMod (p ^ n))
    (ha : ((g ^ j)⁻¹ * s) (zt ε p L) = zt ε p L) (hb : (g ^ N) (zt ε p L) = zt ε p L)
    (hta : Tt ε p L n ((g ^ j)⁻¹ * s) ta) (htb : Tt ε p L n (g ^ N) tb) :
    (∀ k k', k' + j = k → Tt ε p L n ((g ^ k)⁻¹ * s * g ^ k') ta) ∧
    (∀ k k', k' + j = k + N → Tt ε p L n ((g ^ k)⁻¹ * s * g ^ k') (ta + tb)) ∧
    Tt ε p L n (s ^ N) (N * ta + j * tb) := by
  obtain ⟨e, he⟩ := lc_exists ε p (L + n)
  let E : (Ω ≃ₐ[ℚ] Ω) →* ZMod (p ^ (L + n)) :=
    { toFun := e, map_one' := lc_one ε p _ (by omega) e he, map_mul' := lc_mul ε p _ e he }
  have tr : ∀ (x y : Ω ≃ₐ[ℚ] Ω) t, E.toHomUnits x = E.toHomUnits y → Tt ε p L n y t → Tt ε p L n x t := by
    intro x y t hxy h
    have : e x = e y := congrArg Units.val hxy
    unfold Tt at *
    rw [← h, he x, he y, this]
  generalize E.toHomUnits = φ at tr
  have ha' := fix_le hnL ha
  refine ⟨fun k k' hk => tr _ _ _ ?_ hta, fun k k' hk => tr _ _ _ ?_ (tt_mul ha' hta htb),
    tr _ _ _ ?_ (tt_mul (fix_pow ha' N) (tt_pow ha' hta N) (tt_pow (fix_le hnL hb) htb j))⟩
  · subst hk
    simp only [map_mul, map_inv, map_pow, pow_add, mul_inv]
    generalize φ g ^ k' = x
    rw [mul_right_comm, mul_right_comm x⁻¹, inv_mul_cancel, one_mul]
  · simp only [map_mul, map_inv, map_pow]
    have h : φ g ^ k' * φ g ^ j = φ g ^ k * φ g ^ N := by rw [← pow_add, ← pow_add, hk]
    rw [mul_right_comm, mul_right_comm (φ g ^ j)⁻¹]
    congr 1
    rw [inv_mul_eq_iff_eq_mul, mul_left_comm, eq_inv_mul_iff_mul_eq, mul_comm, h]
  · simp only [map_mul, map_inv, map_pow, mul_pow, inv_pow, ← pow_mul]
    rw [mul_comm N j, mul_right_comm, inv_mul_cancel, one_mul]
end GlobalTheory.Glue.CorShap
