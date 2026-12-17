-- Prove2me | solution 1 for Farhat2026.triples_forced
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:14:17.97712+00:00
-- url     : https://prove2.me/submissions/d81717de-614c-45a3-a77c-cb09f097be9d

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib
namespace Farhat2026

open Finset

theorem _root_.solution {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (A : N → Finset M) (hc : copyCost A = 0) (h3 : ∀ a, 3 ≤ (A a).card)
    (hM : Fintype.card M = 3 * Fintype.card N) :
    (∀ a, (A a).card = 3) ∧ ∀ g, recipients A g = 1 := by
  have hr : ∀ g, recipients A g ≤ 1 := by
    intro g
    have := (Finset.sum_eq_zero_iff.mp hc) g (Finset.mem_univ _)
    omega
  have hdc : ∑ a, (A a).card = ∑ g, recipients A g := by
    simp only [recipients, Finset.card_filter]
    rw [Finset.sum_comm]
    congr 1; ext a
    rw [← Finset.card_filter]; congr 1; ext g; simp
  have hup : ∑ g, recipients A g ≤ Fintype.card M := by
    calc ∑ g, recipients A g ≤ ∑ g : M, 1 := Finset.sum_le_sum (fun g _ => hr g)
      _ = Fintype.card M := by simp
  have hlo : 3 * Fintype.card N ≤ ∑ a, (A a).card := by
    calc 3 * Fintype.card N = ∑ a : N, 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun a _ => h3 a)
  refine ⟨fun a => ?_, fun g => ?_⟩
  · by_contra hne
    have hlt : ∑ a : N, 3 < ∑ a, (A a).card :=
      Finset.sum_lt_sum (fun a _ => h3 a) ⟨a, Finset.mem_univ _, lt_of_le_of_ne (h3 a) (Ne.symm hne)⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    omega
  · by_contra hne
    have hlt : ∑ g, recipients A g < ∑ g : M, 1 :=
      Finset.sum_lt_sum (fun g _ => hr g) ⟨g, Finset.mem_univ _, lt_of_le_of_ne (hr g) hne⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hlt
    omega

end Farhat2026

