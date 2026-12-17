-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a195233
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:35.652332+00:00
-- url     : https://prove2.me/submissions/ba226e9b-54d9-49a3-91e2-31ac91c217e9

import Mathlib
import Definitions.hex_da.hex_9a.Def_Sublemma_Rem_oeis_a195233

set_option autoImplicit false

open Problem
open PowerSeries

/-!
Proof. `nb`: any two distinct cells p, q of the triangle have a king-move neighbour r of p that is
strictly closer to q (finite check), so by induction on the king distance the entries of a valid
array differ by at most 2 (`sp`). Hence (`st`) for m >= 1 the arrays with entries in 0..m+1 split
into those avoiding m+1 (the arrays with entries in 0..m) and those reaching m+1, which are the
translates by m-1 of the arrays in 0..2 reaching 2. So a(m+1) - a(m) is constant for m >= 1; with a(1) = 64 and
a(2) = 155 (finite checks, `ev`) this gives a(n+1) = 91n + 64, the recurrence, and the g.f. by
comparing coefficients.
-/

-- Credit: argument ported from the merged A195235 proof by @kristianstoyl.
open Problem PowerSeries

def D (p q : Cell) := max (Nat.dist p.1.1 q.1.1) (Nat.dist p.1.2 q.1.2)

theorem nb : ∀ p q : Cell, D p q ≤ 2 ∧ (p = q ∨ ∃ r : Cell, Adj p.1 r.1 ∧ D r q < D p q) := by
  unfold Adj D; decide

theorem sp {n} {f : Cell → Fin (n + 1)} (hf : Good f) (p q : Cell) : (f p : ℕ) ≤ f q + 2 := by
  suffices (f p : ℕ) ≤ f q + D p q by have := (nb p q).1; omega
  induction h : D p q using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    obtain rfl | ⟨r, ha, hr⟩ := (nb p q).2
    · simp
    · have := abs_le.1 (hf p r ha)
      have := ih _ (h ▸ hr) r rfl
      omega

open Classical in
theorem st (m : ℕ) (hm : 1 ≤ m) : a (m + 1) = a m +
    Fintype.card {g : {g : Cell → Fin 3 // Good g} // ∃ p, (g.1 p : ℕ) = 2} := by
  unfold a
  rw [← Fintype.card_congr (Equiv.sumCompl fun x : {f : Cell → Fin (m + 1 + 1) // Good f} =>
    ∃ p, (x.1 p : ℕ) = m + 1), Fintype.card_sum, add_comm]
  refine congrArg₂ _ ?_ ?_
  · exact Fintype.card_congr ⟨fun x => ⟨fun p => ⟨x.1.1 p, by
        have := (x.1.1 p).2; have : (x.1.1 p : ℕ) ≠ m + 1 := fun e => x.2 ⟨p, e⟩; omega⟩, x.1.2⟩,
      fun g => ⟨⟨fun p => ⟨g.1 p, by have := (g.1 p).2; omega⟩, g.2⟩, fun ⟨p, h⟩ => (g.1 p).2.ne h⟩,
      fun _ => rfl, fun _ => rfl⟩
  · exact Fintype.card_congr ⟨fun x => ⟨⟨fun p => ⟨x.1.1 p - (m - 1), by
          obtain ⟨q, h⟩ := x.2; have := sp x.1.2 q p; have := (x.1.1 p).2; omega⟩, fun p q h => by
          obtain ⟨r, e⟩ := x.2
          have := sp x.1.2 r p; have := sp x.1.2 r q; have := abs_le.1 (x.1.2 p q h)
          rw [abs_le]; dsimp only; omega⟩, by
          obtain ⟨q, h⟩ := x.2; exact ⟨q, by dsimp only; omega⟩⟩,
      fun g => ⟨⟨fun p => ⟨g.1.1 p + (m - 1), by have := (g.1.1 p).2; omega⟩, fun p q h => by
          have := abs_le.1 (g.1.2 p q h)
          rw [abs_le]; dsimp only; omega⟩, by
          obtain ⟨q, h⟩ := g.2; exact ⟨q, by dsimp only; omega⟩⟩,
      fun ⟨⟨f, hf⟩, q, h⟩ => by
        ext p; have := sp hf q p; dsimp only at h ⊢; omega,
      fun g => by ext p; simp⟩

instance (n) (f : Cell → Fin (n + 1)) : Decidable (Good f) := by unfold Good Adj; infer_instance

theorem ev {n} (k) (h : Fintype.card {f : Cell → Fin (n + 1) // Good f} = k) : a n = k := by
  unfold a; convert h

theorem solution :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 2 =
        X * (64 + 27 * X) ∧
    ∀ n : ℕ, 2 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by
  have h : ∀ n, (a (n + 1) : ℤ) = 91 * n + 64 := by
    have h1 : a 1 = 64 := ev _ (by decide +kernel)
    have h2 : a (1 + 1) = 155 := ev _ (by decide +kernel)
    have := st 1 le_rfl
    intro n; induction n with
    | zero => simp [h1]
    | succ n ih => have := st (n + 1) (by omega); push_cast; omega
  have q : ∀ n, (a (n + 1) : ℚ) = 91 * n + 64 := fun n => by exact_mod_cast h n
  refine ⟨?_, fun n hn => ?_⟩
  · rw [show ∀ G : ℚ⟦X⟧, G * (1 - X) ^ 2 = G - X * (C 2 * G) + X * (X * G) from fun _ => by
      rw [map_ofNat]; ring, show (X : ℚ⟦X⟧) * (64 + 27 * X) = X * C 64 + X * (X * C 27) by
      rw [map_ofNat, map_ofNat]; ring]
    ext (_ | _ | _ | k) <;> simp [coeff_succ_X_mul, coeff_X, q] <;> push_cast <;> ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have := h (m + 2); have := h (m + 1); have := h m
    show (a (m + 2 + 1) : ℤ) = 2 * a (m + 1 + 1) - a (m + 1)
    push_cast at *; omega
