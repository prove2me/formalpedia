-- Prove2me | solution 1 for EvenCycleTuran.EvenCount.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:58:47.479814+00:00
-- url     : https://prove2.me/submissions/3e800601-41df-42ed-bcb0-8c360aae7929

import Mathlib
import Definitions.hex_05.hex_2b.Def_EvenCycleTuran_EvenCount_Setting
import Theorems.hex_b4.hex_b8.Thm_EvenCycleTuran_EvenCount_claim_1

open Finset SimpleGraph EvenCycleTuran.EvenCount

theorem solution (k : ℕ) (hk : 2 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : (cycleGraph (2 * k)).Free G) :
    ∑ p ∈ offDiagPairs V, codegPair G p ≤ (k - 1) * Fintype.card V ^ 2 := by
  set f : V × V → ℕ := fun x => EvenCycleTuran.C4Count.codeg G x.1 x.2
  -- each unordered pair of distinct vertices has exactly two orderings
  have hfib : ∀ p ∈ offDiagPairs V,
      #((univ : Finset V).offDiag.filter (fun x : V × V => s(x.1, x.2) = p)) = 2 := by
    intro p hp
    induction p using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa [offDiagPairs] using hp
      rw [card_eq_two]
      refine ⟨(a, b), (b, a), by simp [hab], ?_⟩
      ext ⟨x, y⟩
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, Sym2.eq_iff, mem_insert,
        mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h | h⟩ <;> tauto
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hab, hab.symm]
  have hsum : 2 * ∑ p ∈ offDiagPairs V, codegPair G p = ∑ x ∈ (univ : Finset V).offDiag, f x := by
    rw [← sum_fiberwise_of_maps_to (g := fun x : V × V => s(x.1, x.2)) (t := offDiagPairs V)]
    · rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [sum_congr rfl (g := fun _ => codegPair G p), sum_const, hfib p hp, smul_eq_mul]
      intro x hx
      obtain ⟨-, rfl⟩ := mem_filter.1 hx
      rfl
    · intro x hx
      simpa [offDiagPairs] using (mem_offDiag.1 hx).2.2
  have hrow : ∑ x ∈ (univ : Finset V).offDiag, f x =
      ∑ a, ∑ b ∈ univ.erase a, EvenCycleTuran.C4Count.codeg G a b := by
    have hod : (univ : Finset V).offDiag = univ.filter (fun x : V × V => x.1 ≠ x.2) := by
      ext x; simp
    rw [hod, sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext b; simp [eq_comm]
  have hle : ∑ a : V, ∑ b ∈ univ.erase a, EvenCycleTuran.C4Count.codeg G a b ≤
      Fintype.card V * ((2 * k - 2) * Fintype.card V) := by
    calc _ ≤ ∑ _a : V, (2 * k - 2) * Fintype.card V :=
          sum_le_sum fun a _ => EvenCycleTuran.EvenCount.claim_1 k hk G hG a
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  have h2 : 2 * k - 2 = 2 * (k - 1) := by omega
  rw [h2] at hle
  have : 2 * ∑ p ∈ offDiagPairs V, codegPair G p ≤ 2 * ((k - 1) * Fintype.card V ^ 2) := by
    rw [hsum, hrow]
    calc _ ≤ _ := hle
      _ = _ := by ring
  omega
