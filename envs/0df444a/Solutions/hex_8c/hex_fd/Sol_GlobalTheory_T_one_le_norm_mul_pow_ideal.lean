-- Prove2me | solution 1 for GlobalTheory.T.one_le_norm_mul_pow_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:58:38.8528+00:00
-- url     : https://prove2.me/submissions/cf7af36a-816a-43d6-a107-d0612bbf3060

import Mathlib
import Definitions.hex_ad.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdeal
import Mathlib
import Definitions.hex_53.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdealStatement
import Theorems.hex_60.hex_29.Thm_GlobalTheory_one_le_absNorm_mul_absNorm_pow_of_forall_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (I J : Submodule (𝓞 K) K) (hI : I.FG) (hJ : J.FG) (i : ℕ), I ≠ ⊥ → J ≠ ⊥ → (∀ y ∈ I, ∀ b ∈ J, IsIntegral ℤ (b ^ i * y)) → 1 ≤ FractionalIdeal.absNorm (⟨I, FractionalIdeal.isFractional_of_fg hI⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) * FractionalIdeal.absNorm (⟨J, FractionalIdeal.isFractional_of_fg hJ⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ i := by
  first | exact @GlobalTheory.one_le_absNorm_mul_absNorm_pow_of_forall_isIntegral | exact GlobalTheory.one_le_absNorm_mul_absNorm_pow_of_forall_isIntegral | (intros; apply GlobalTheory.one_le_absNorm_mul_absNorm_pow_of_forall_isIntegral <;> assumption)
end _root_.GlobalTheory.T
