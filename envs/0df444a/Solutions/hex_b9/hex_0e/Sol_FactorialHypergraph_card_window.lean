-- Prove2me | solution 1 for FactorialHypergraph.card_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:10:59.30204+00:00
-- url     : https://prove2.me/submissions/7b833f3d-55d0-4213-bc18-74dc8ee0e059

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (u d r : ℕ) (hd : 0 < d) (hr : r < d) :
    ((Finset.Ico u (u + d)).filter (fun t => t % d = r)).card = 1 := by
  classical
  have hinj : Set.InjOn (fun t => t % d) (Finset.Ico u (u + d)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_Ico, Set.mem_Ico] at hx hy
    have hmod : x % d = y % d := hxy
    have hdvd : (d : ℤ) ∣ (y : ℤ) - x := (Nat.modEq_iff_dvd (n := d) (a := x) (b := y)).mp hmod
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    omega
  have himg : (Finset.Ico u (u + d)).image (fun t => t % d) = Finset.range d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
    · rw [Finset.card_image_of_injOn hinj]
      simp
  have hex : ∃ t ∈ Finset.Ico u (u + d), t % d = r := by
    have : r ∈ (Finset.Ico u (u + d)).image (fun t => t % d) := by
      rw [himg]; exact Finset.mem_range.mpr hr
    simpa using this
  obtain ⟨t, ht, htr⟩ := hex
  refine Finset.card_eq_one.mpr ⟨t, ?_⟩
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨Finset.mem_filter.mpr ⟨ht, htr⟩, ?_⟩
  intro y hy
  simp only [Finset.mem_filter] at hy
  exact hinj hy.1 ht (by show y % d = t % d; rw [hy.2, htr])
end FactorialHypergraph
