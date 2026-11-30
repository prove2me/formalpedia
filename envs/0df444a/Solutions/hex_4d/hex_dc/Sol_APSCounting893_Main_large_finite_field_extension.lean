-- Prove2me | solution 1 for APSCounting893.Main.large_finite_field_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:23:07.271785+00:00
-- url     : https://prove2.me/submissions/f9478662-9605-49d5-bed9-7b34171fd041

import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Finite.Extension
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma large_finite_field_extension_proof (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (B : ℕ) :
    B<Nat.card (FiniteField.Extension K p (B.bits.length+1)) ∧
      Module.finrank K (FiniteField.Extension K p (B.bits.length+1))=B.bits.length+1 ∧
      Function.Injective (algebraMap K (FiniteField.Extension K p (B.bits.length+1))) := by
  have hBound : B<2^B.bits.length := by
    simpa only [Nat.size_eq_bits_len] using Nat.lt_size_self B
  have hPower : B<2^(B.bits.length+1) :=
    hBound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hCard : 2≤Nat.card K := Finite.one_lt_card
  refine ⟨?_,FiniteField.finrank_extension K p _,(algebraMap K _).injective⟩
  rw [FiniteField.natCard_extension]
  exact hPower.trans_le (Nat.pow_le_pow_left hCard _)
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (B : ℕ) :
    B<Nat.card (FiniteField.Extension K p (B.bits.length+1)) ∧
      Module.finrank K (FiniteField.Extension K p (B.bits.length+1))=B.bits.length+1 ∧
      Function.Injective (algebraMap K (FiniteField.Extension K p (B.bits.length+1))) := by
  exact APSCounting893.Main.large_finite_field_extension_proof K p B
