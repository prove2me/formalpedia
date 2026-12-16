-- Prove2me | solution 1 for Lu2026OA.lem_necessary_inv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:58:25.871295+00:00
-- url     : https://prove2.me/submissions/52eca217-43da-467a-a417-ebec83600e01

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution {G : Type} [AddCommGroup G] [Fintype G]
    (hG : ∃! u : G, addOrderOf u = 2) : ¬ ∃ D : Fin 4 → G → G, IsDiffMatrix 4 D := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨u, hu, huniq⟩ := hG
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hnu : -u = u := by
    have h2 : 2 • u = 0 := by rw [← hu]; exact addOrderOf_nsmul_eq_zero u
    rw [two_nsmul] at h2
    exact neg_eq_of_add_eq_zero_left h2
  have SUM : ∑ g : G, g = u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hz : ∑ g ∈ Finset.univ.erase u, g = 0 := by
      refine Finset.sum_involution (fun g _ => -g) ?_ ?_ ?_ ?_
      · intro g _; simp
      · intro g hg hne h
        have h2 : 2 • g = 0 := by
          rw [two_nsmul]; nth_rewrite 1 [← h]; simp
        have : addOrderOf g = 2 := addOrderOf_eq_prime h2 hne
        exact (Finset.mem_erase.mp hg).1 (huniq g this)
      · intro g hg
        rw [Finset.mem_erase] at hg ⊢
        refine ⟨fun h => hg.1 ?_, Finset.mem_univ _⟩
        rw [← neg_neg g, h, hnu]
      · intro g _; simp
    rw [hz, add_zero]
  have hsum : ∀ f : G → G, Function.Bijective f → ∑ j, f j = u := by
    intro f hf
    rw [Function.Bijective.sum_comp hf (fun x => x)]
    exact SUM
  have h10 := hsum _ (hD 1 0 (by decide))
  have h20 := hsum _ (hD 2 0 (by decide))
  have h21 := hsum _ (hD 2 1 (by decide))
  have e : ∑ j, (D 2 j - D 1 j) = ∑ j, (D 2 j - D 0 j) - ∑ j, (D 1 j - D 0 j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    abel
  rw [h21, h20, h10, sub_self] at e
  exact hu0 e


