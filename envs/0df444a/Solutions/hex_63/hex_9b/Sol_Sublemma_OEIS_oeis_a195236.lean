-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a195236
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:44.656847+00:00
-- url     : https://prove2.me/submissions/c77927da-cab2-4507-a175-0b9a1d4d46f7

import Mathlib
import Definitions.hex_fd.hex_b0.Def_Sublemma_Rem_oeis_a195236

set_option autoImplicit false

open Problem

/-!
Proof. `nb`: any two distinct cells p, q of the triangle have a king-move neighbour r of p that is
strictly closer to q (finite check), so by induction on the king distance the entries of a valid
array differ by at most 5 (`sp`). Hence (`st`) for m >= 4 the arrays with entries in 0..m+1 split
into those avoiding m+1 (the arrays with entries in 0..m) and those reaching m+1, which are the
translates by m-4 of the arrays in 0..5 reaching 5. So a(m+1) - a(m) is constant for m >= 4.
-/

-- Credit: argument ported from the merged A195235 proof by @kristianstoyl.
open Problem

def D (p q : Cell) := max (Nat.dist p.1.1 q.1.1) (Nat.dist p.1.2 q.1.2)

theorem nb : ∀ p q : Cell, D p q ≤ 5 ∧ (p = q ∨ ∃ r : Cell, Adj p.1 r.1 ∧ D r q < D p q) := by
  unfold Adj D; decide

theorem sp {n} {f : Cell → Fin (n + 1)} (hf : Good f) (p q : Cell) : (f p : ℕ) ≤ f q + 5 := by
  suffices (f p : ℕ) ≤ f q + D p q by have := (nb p q).1; omega
  induction h : D p q using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    obtain rfl | ⟨r, ha, hr⟩ := (nb p q).2
    · simp
    · have := abs_le.1 (hf p r ha)
      have := ih _ (h ▸ hr) r rfl
      omega

open Classical in
theorem st (m : ℕ) (hm : 4 ≤ m) : a (m + 1) = a m +
    Fintype.card {g : {g : Cell → Fin 6 // Good g} // ∃ p, (g.1 p : ℕ) = 5} := by
  unfold a
  rw [← Fintype.card_congr (Equiv.sumCompl fun x : {f : Cell → Fin (m + 1 + 1) // Good f} =>
    ∃ p, (x.1 p : ℕ) = m + 1), Fintype.card_sum, add_comm]
  refine congrArg₂ _ ?_ ?_
  · exact Fintype.card_congr ⟨fun x => ⟨fun p => ⟨x.1.1 p, by
        have := (x.1.1 p).2; have : (x.1.1 p : ℕ) ≠ m + 1 := fun e => x.2 ⟨p, e⟩; omega⟩, x.1.2⟩,
      fun g => ⟨⟨fun p => ⟨g.1 p, by have := (g.1 p).2; omega⟩, g.2⟩, fun ⟨p, h⟩ => (g.1 p).2.ne h⟩,
      fun _ => rfl, fun _ => rfl⟩
  · exact Fintype.card_congr ⟨fun x => ⟨⟨fun p => ⟨x.1.1 p - (m - 4), by
          obtain ⟨q, h⟩ := x.2; have := sp x.1.2 q p; have := (x.1.1 p).2; omega⟩, fun p q h => by
          obtain ⟨r, e⟩ := x.2
          have := sp x.1.2 r p; have := sp x.1.2 r q; have := abs_le.1 (x.1.2 p q h)
          rw [abs_le]; dsimp only; omega⟩, by
          obtain ⟨q, h⟩ := x.2; exact ⟨q, by dsimp only; omega⟩⟩,
      fun g => ⟨⟨fun p => ⟨g.1.1 p + (m - 4), by have := (g.1.1 p).2; omega⟩, fun p q h => by
          have := abs_le.1 (g.1.2 p q h)
          rw [abs_le]; dsimp only; omega⟩, by
          obtain ⟨q, h⟩ := g.2; exact ⟨q, by dsimp only; omega⟩⟩,
      fun ⟨⟨f, hf⟩, q, h⟩ => by
        ext p; have := sp hf q p; dsimp only at h ⊢; omega,
      fun g => by ext p; simp⟩

theorem solution : ∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := st (m + 1) (by omega)
  have h2 := st m (by omega)
  show (a (m + 1 + 1) : ℤ) = 2 * a (m + 1) - a m
  omega
