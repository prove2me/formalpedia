-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.tt_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:38:31.701284+00:00
-- url     : https://prove2.me/submissions/9567ed22-d237-4623-99bc-e9a6886afafe

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_d5.hex_38.Thm_GlobalTheory_Glue_IsNTr_isPrimitiveRoot_zt
import Theorems.hex_36.hex_98.Thm_GlobalTheory_Glue_IsNTr_zt_pow
import Theorems.hex_a9.hex_de.Thm_GlobalTheory_NTr_zt_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
variable {ε : Ω →+* ℂ} {p : ℕ} [Fact p.Prime] {L n : ℕ}
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution {g : Ω ≃ₐ[ℚ] Ω} (hg : g (zt ε p L) = zt ε p L) : ∃ t, Tt ε p L n g t := by
  have hpp : p.Prime := Fact.out
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  have hζ := IsNTr.isPrimitiveRoot_zt ε p (L + n)
  have h0 : zt ε p (L + n) ≠ 0 := hζ.ne_zero (pow_ne_zero _ hpp.ne_zero)
  have h1 : (g (zt ε p (L + n)) / zt ε p (L + n)) ^ p ^ n = 1 := by
    rw [div_pow, ← map_pow, IsNTr.zt_pow, hg,
      div_self ((IsNTr.isPrimitiveRoot_zt ε p L).ne_zero (pow_ne_zero _ hpp.ne_zero))]
  obtain ⟨i, hi, he⟩ := (IsNTr.isPrimitiveRoot_zt ε p n).eq_pow_of_pow_eq_one h1
  exact ⟨i, by rw [Tt, ZMod.val_natCast_of_lt hi, he, div_mul_cancel₀ _ h0]⟩
end GlobalTheory.Glue.CorShap
