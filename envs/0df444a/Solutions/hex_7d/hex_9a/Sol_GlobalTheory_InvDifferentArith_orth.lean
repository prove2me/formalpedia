-- Prove2me | solution 1 for GlobalTheory.InvDifferentArith.orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:26.967479+00:00
-- url     : https://prove2.me/submissions/b96652d5-1826-406a-aae1-083466adee75

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Theorems.hex_95.hex_2c.Thm_GlobalTheory_InvDifferentArith_exists_aut
import Theorems.hex_98.hex_4d.Thm_GlobalTheory_InvDifferentArith_comp_eq_iff
import Theorems.hex_90.hex_68.Thm_GlobalTheory_InvDifferentArith_orth_aut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.InvDifferentArith
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.InvDifferentArith
theorem _root_.solution (φ₀ σ : E →+* C) :
    ∑ k, φ₀ ((integralBasis E).traceDual k) * σ (integralBasis E k) = if σ = φ₀ then 1 else 0 := by
  obtain ⟨h, rfl⟩ := exists_aut φ₀ σ
  have := orth_aut φ₀ h
  rw [comp_eq_iff]
  exact this
end GlobalTheory.InvDifferentArith
