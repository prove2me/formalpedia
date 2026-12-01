-- Prove2me | solution 1 for SmithLCMForma.dvd_radical_of_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:53.18841+00:00
-- url     : https://prove2.me/submissions/0969546c-8a82-4f17-8156-0ef1a0b15c85

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic
import Definitions.hex_e5.hex_a3.Def_SmithLCMForma

set_option autoImplicit true
open ArithmeticFunction Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius
open SmithLCMForma
variable {R : Type*} [CommRing R]
namespace SmithLCMForma
theorem _root_.solution {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hsq : Squarefree d) :
    d ∣ radical n := by
  rw [Nat.radical_eq_prod_primeFactors]
  have : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  rw [this]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn)
end SmithLCMForma
