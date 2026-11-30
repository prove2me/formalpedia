-- Prove2me | solution 1 for FactorialHypergraph.collision_criterion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:00.726665+00:00
-- url     : https://prove2.me/submissions/bc8baa49-cd04-45e3-a2da-536d5381c024

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Theorems.hex_09.hex_51.Thm_FactorialHypergraph_factorial_mul_prod_Ioc

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L i j q : ℕ} (hq : q.Prime) (hqL : L < q)
    (hij : i ≤ j) (hjL : j ≤ L) :
    (i.factorial ≡ j.factorial [MOD q] ↔ (∏ r ∈ Finset.Ioc i j, r) ≡ 1 [MOD q]) ∧
    ((∏ r ∈ Finset.Ioc i j, r) ≡ 1 [MOD q] ↔
      (q : ℤ) ∣ ((∏ r ∈ Finset.Ioc i j, r : ℕ) : ℤ) - 1) := by
  have hiL : i ≤ L := le_trans hij hjL
  -- `q` does not divide `i!`
  have hcop : Nat.Coprime q i.factorial := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hdvd
    obtain ⟨p, hp, hple, hpdvd⟩ : ∃ p, p.Prime ∧ p ≤ i ∧ p ∣ i.factorial := by
      exact ⟨q, hq, (Nat.Prime.dvd_factorial hq).mp hdvd, hdvd⟩
    have := (Nat.Prime.dvd_factorial hq).mp hdvd
    omega
  set P : ℕ := ∏ r ∈ Finset.Ioc i j, r with hP
  have hfac : (j.factorial : ℤ) = (i.factorial : ℤ) * (P : ℤ) := by
    rw [hP, ← factorial_mul_prod_Ioc hij]; push_cast; ring
  have hqi : ¬ ((q : ℤ) ∣ (i.factorial : ℤ)) := by
    intro hdvd
    exact (Nat.Prime.coprime_iff_not_dvd hq).mp hcop
      (Int.ofNat_dvd.mp (by exact_mod_cast hdvd))
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  constructor
  · rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd, hfac]
    have hrw : (i.factorial : ℤ) * (P : ℤ) - (i.factorial : ℤ)
        = -((i.factorial : ℤ) * ((1 : ℤ) - (P : ℤ))) := by ring
    rw [hrw, dvd_neg]
    constructor
    · intro h
      rcases hqp.dvd_mul.mp h with h1 | h2
      · exact absurd h1 hqi
      · exact h2
    · intro h
      exact Dvd.dvd.mul_left h _
  · rw [Nat.modEq_iff_dvd]
    push_cast
    exact (dvd_sub_comm)
end FactorialHypergraph
