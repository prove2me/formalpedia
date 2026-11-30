-- Prove2me | solution 1 for FactorialHypergraph.sum_Icc_divisors_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:56:58.599557+00:00
-- url     : https://prove2.me/submissions/ed568616-cad2-492a-9e15-0c70880f5d0e

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d (n / d)
      = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), g d m := by
  classical
  have hL : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d (n / d)
      = ∑ x ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun x => x.2 ∣ x.1),
          g x.2 (x.1 / x.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun d _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, hn0⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hd; omega),
        le_trans (Nat.le_of_dvd (by omega) hd) hn.2⟩, hd⟩
    · rintro ⟨-, hd⟩
      exact ⟨hd, by omega⟩
  have hR : ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), g d m
      = ∑ x ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun x => x.1 * x.2 ≤ N),
          g x.1 x.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun m _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm1, hm2⟩
      exact ⟨⟨hm1, le_trans hm2 (Nat.div_le_self _ _)⟩, by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (show 0 < d by omega)).mp hm2⟩
    · rintro ⟨⟨hm1, -⟩, hle⟩
      exact ⟨hm1, (Nat.le_div_iff_mul_le (show 0 < d by omega)).mpr (by
        simpa [Nat.mul_comm] using hle)⟩
  rw [hL, hR]
  refine Finset.sum_nbij' (i := fun x => (x.2, x.1 / x.2)) (j := fun y => (y.1 * y.2, y.1))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨⟨hn1, hnN⟩, hd1, hdN⟩, hdvd⟩ := hx
    obtain ⟨k, rfl⟩ := hdvd
    have hd0 : 0 < d := by omega
    rw [Nat.mul_div_cancel_left _ hd0]
    refine ⟨⟨⟨hd1, hdN⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> nlinarith [hn1, hnN]
  · rintro ⟨d, m⟩ hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hy ⊢
    obtain ⟨⟨⟨hd1, hdN⟩, hm1, hmN⟩, hle⟩ := hy
    refine ⟨⟨⟨?_, hle⟩, hd1, hdN⟩, ⟨m, rfl⟩⟩
    nlinarith
  · rintro ⟨n, d⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨hn1, hnN⟩, hd1, hdN⟩, hdvd⟩ := hx
    have hd0 : 0 < d := by omega
    simp [Nat.mul_div_cancel' hdvd]
  · rintro ⟨d, m⟩ hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hy
    obtain ⟨⟨⟨hd1, hdN⟩, hm1, hmN⟩, hle⟩ := hy
    have hd0 : 0 < d := by omega
    simp [Nat.mul_div_cancel_left _ hd0]
  · rintro ⟨n, d⟩ _
    rfl
end FactorialHypergraph
