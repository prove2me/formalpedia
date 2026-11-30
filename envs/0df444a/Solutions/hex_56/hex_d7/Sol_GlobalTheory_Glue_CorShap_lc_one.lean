-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.lc_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:37:51.981978+00:00
-- url     : https://prove2.me/submissions/3de1c6ce-a8fd-4065-9ad0-0e3fc769f937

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
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution (ε : Ω →+* ℂ) (p : ℕ) [Fact p.Prime] (M : ℕ) (hM : 1 ≤ M) (e : (Ω ≃ₐ[ℚ] Ω) → ZMod (p ^ M))
    (he : ∀ g, g (zt ε p M) = zt ε p M ^ (e g).val) : e 1 = 1 := by
  have hpp : p.Prime := Fact.out
  haveI : NeZero (p ^ M) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  haveI : Fact (1 < p ^ M) := ⟨Nat.one_lt_pow (by omega) hpp.one_lt⟩
  have hζ := IsNTr.isPrimitiveRoot_zt ε p M
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← he, AlgEquiv.one_apply, ZMod.val_one, pow_one]
end GlobalTheory.Glue.CorShap
