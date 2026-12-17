-- Prove2me | solution 1 for Sublemma.MO.mo_472150
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:06:55.109129+00:00
-- url     : https://prove2.me/submissions/20d7876d-fe7f-4861-8fc0-c111e18789f1

import Mathlib
import Definitions.hex_38.hex_1f.Def_Sublemma_Rem_mo_472150

set_option autoImplicit false

open Problem

namespace OMA.W2Jordan

open Problem ArithmeticFunction

/-- The Jordan function as an arithmetic function. -/
def J (k : ℕ) : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else jordan k n, by simp⟩

theorem J_apply (k n : ℕ) (hn : n ≠ 0) : J k n = jordan k n := by
  show (if n = 0 then 0 else jordan k n) = jordan k n
  rw [if_neg hn]

theorem J_mult (k : ℕ) : (J k).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · rw [J_apply k 1 one_ne_zero]
    simp [jordan]
  · intro m n hmn
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    rw [J_apply k _ (Nat.mul_ne_zero hm.ne' hn.ne'), J_apply k _ hm.ne', J_apply k _ hn.ne']
    unfold jordan
    rw [Nat.primeFactors_mul hm.ne' hn.ne', Finset.prod_union hmn.disjoint_primeFactors]
    push_cast
    ring

theorem sum_pp (k p : ℕ) (hp : p.Prime) (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1), J k (p ^ i) = ((p : ℚ) ^ k) ^ a := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction a with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
    exact (J_mult k).map_one
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, J_apply k _ (pow_ne_zero _ hp.ne_zero)]
    unfold jordan
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero a) hp, Finset.prod_singleton]
    push_cast
    field_simp
    ring

theorem conv_eq (k : ℕ) :
    J k * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) =
      ((ArithmeticFunction.pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ ((J_mult k).mul isMultiplicative_zeta.natCast)
    _ isMultiplicative_pow.natCast]
  intro p i hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_pp k p hp i, natCoe_apply, pow_apply]
  rw [if_neg (by
    rintro ⟨_, h⟩
    exact pow_ne_zero i hp.ne_zero h)]
  push_cast
  ring

end OMA.W2Jordan

theorem solution : ∀ k n : ℕ, 0 < n → ∑ d ∈ n.divisors, jordan k d = (n : ℚ) ^ k := by
  intro k n hn
  have h1 : ∑ d ∈ n.divisors, Problem.jordan k d =
      ∑ d ∈ n.divisors, OMA.W2Jordan.J k d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [OMA.W2Jordan.J_apply k d (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  rw [h1, ← ArithmeticFunction.coe_mul_zeta_apply, OMA.W2Jordan.conv_eq,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply, if_neg (by omega)]
  push_cast
  ring
