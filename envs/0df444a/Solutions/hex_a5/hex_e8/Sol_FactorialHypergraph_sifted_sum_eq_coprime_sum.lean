-- Prove2me | solution 1 for FactorialHypergraph.sifted_sum_eq_coprime_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:58.558906+00:00
-- url     : https://prove2.me/submissions/ab8cb890-99db-4bbc-832b-47322a83554e

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution {P : Finset ℕ} (hP : ∀ ℓ ∈ P, Nat.Prime ℓ)
    (A : Finset ℕ) (a : ℕ → ℝ) :
    ∑ n ∈ A with (∀ ℓ ∈ P, ¬ (ℓ ∣ n)), a n
      = ∑ n ∈ A with Nat.Coprime n (∏ ℓ ∈ P, ℓ), a n := by
  classical
  refine Finset.sum_congr (Finset.filter_congr (fun n _ => ?_)) (fun _ _ => rfl)
  constructor
  · intro h
    refine Nat.Coprime.prod_right (fun ℓ hl => ?_)
    exact ((hP ℓ hl).coprime_iff_not_dvd.mpr (h ℓ hl)).symm
  · intro h ℓ hl hdvd
    have h1 : ℓ ∣ Nat.gcd n (∏ ℓ ∈ P, ℓ) :=
      Nat.dvd_gcd hdvd (Finset.dvd_prod_of_mem _ hl)
    rw [Nat.Coprime] at h
    rw [h] at h1
    exact (hP ℓ hl).one_lt.ne' (Nat.dvd_one.mp h1)
end FactorialHypergraph
