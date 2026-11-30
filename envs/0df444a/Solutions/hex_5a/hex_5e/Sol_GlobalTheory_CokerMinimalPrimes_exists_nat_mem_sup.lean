-- Prove2me | solution 1 for GlobalTheory.CokerMinimalPrimes.exists_nat_mem_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T12:14:36.038045+00:00
-- url     : https://prove2.me/submissions/444a7ee7-2dc0-4da8-9602-d44ab1032ed7

import Mathlib
import Definitions.hex_de.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulMemRangePiQuotientMinimalPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CokerMinimalPrimes
namespace GlobalTheory.CokerMinimalPrimes
theorem _root_.solution (B : Type) [CommRing B] [Module.Finite ℤ B]
    {P Q : Ideal B} (hP : P ∈ minimalPrimes B) (hQ : Q ∈ minimalPrimes B) (hPQ : P ≠ Q) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : B) ∈ P ⊔ Q := by
  have hQm : Minimal (fun q : Ideal B => q.IsPrime ∧ ⊥ ≤ q) Q := hQ
  have hPm : Minimal (fun q : Ideal B => q.IsPrime ∧ ⊥ ≤ q) P := hP
  have hnle : ¬ P ≤ Q := fun h => hPQ (hQm.eq_of_le hPm.1 h)
  haveI : Q.IsPrime := hQm.1.1
  obtain ⟨p, hpP, hpQ⟩ := Set.not_subset.mp hnle
  have hx : Ideal.Quotient.mk Q p ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hxI : Ideal.Quotient.mk Q p ∈ Ideal.map (Ideal.Quotient.mk Q) P :=
    Ideal.mem_map_of_mem _ hpP
  have hne := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) hx hxI
    (Algebra.IsIntegral.isIntegral _)
  obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Ideal.mem_comap, eq_intCast, ← map_intCast (Ideal.Quotient.mk Q),
    Ideal.mem_quotient_iff_mem_sup] at hk
  refine ⟨k.natAbs, by simpa using hk0, ?_⟩
  rcases Int.natAbs_eq k with h | h
  · rw [h, Int.cast_natCast] at hk; exact hk
  · rw [h, Int.cast_neg, Int.cast_natCast] at hk; simpa using (P ⊔ Q).neg_mem hk
end GlobalTheory.CokerMinimalPrimes
