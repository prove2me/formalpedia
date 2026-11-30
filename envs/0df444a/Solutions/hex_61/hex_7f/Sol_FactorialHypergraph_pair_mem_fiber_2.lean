-- Prove2me | solution 2 for FactorialHypergraph.pair_mem_fiber
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:20:25.980123+00:00
-- url     : https://prove2.me/submissions/01e5ff49-4f26-4cea-83af-7c5b2b429573

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset
theorem fmod_aux {i q : ℕ} (h : q ∣ fq i) :
    i.factorial ≡ (i + 2).factorial [MOD q] := by
  have hle : i.factorial ≤ (i + 2).factorial := Nat.factorial_le (by omega)
  have hid : (i + 2).factorial - i.factorial = i.factorial * fq i := by
    have h1 : (i + 2).factorial = (i + 2) * ((i + 1) * i.factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [h1]; unfold fq
    have : (i + 2) * ((i + 1) * i.factorial) = i.factorial * (i ^ 2 + 3 * i + 1) + i.factorial := by ring
    rw [this]; omega
  exact (Nat.modEq_iff_dvd' hle).2 (hid ▸ dvd_mul_of_dvd_right h _)

theorem solution {L i q : ℕ} (h : q ∣ fq i) (hi : 2 ≤ i) (hiL : i + 2 ≤ L) :
    i ∈ fiber L q i.factorial ∧ (i + 2) ∈ fiber L q i.factorial := by
  simp only [fiber, V, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨⟨hi, by omega⟩, Nat.ModEq.refl _⟩, ⟨⟨by omega, hiL⟩, (fmod_aux h).symm⟩⟩

