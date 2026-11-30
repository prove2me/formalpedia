-- Prove2me | solution 2 for FactorialHypergraph.coprime_of_mem_sieveDivisors
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T18:09:17.997138+00:00
-- url     : https://prove2.me/submissions/b91c7b7e-5df6-4f91-b1e8-ee7cbb6624e8

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {m d : ℕ} {z : ℝ}
    (hd : d ∈ sieveDivisors (sievePrimes m z)) : Nat.Coprime d m ∧ 0 < d := by
  classical
  simp only [sieveDivisors, Finset.mem_image, Finset.mem_powerset] at hd
  obtain ⟨t, ht, rfl⟩ := hd
  have hmem : ∀ ℓ ∈ t, ℓ.Prime ∧ ¬ ℓ ∣ 10 * m := by
    intro ℓ h
    have := ht h
    simp only [sievePrimes, Finset.mem_filter] at this
    exact this.2
  refine ⟨Nat.Coprime.prod_left fun ℓ h => ?_, Finset.prod_pos fun ℓ h => (hmem ℓ h).1.pos⟩
  exact (Nat.Prime.coprime_iff_not_dvd (hmem ℓ h).1).2 (fun hdv => (hmem ℓ h).2 (dvd_mul_of_dvd_right hdv 10))

