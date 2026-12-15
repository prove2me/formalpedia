-- Prove2me | solution 1 for ElliottHalberstam.half_le_E
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:24:21.656726+00:00
-- url     : https://prove2.me/submissions/8861ec31-3efd-433c-8d31-2e4240a34278

import Mathlib
import Definitions.hex_c9.hex_52.Def_EH_Endpoint

open Finset Real
open ElliottHalberstam
theorem solution {x q : ℕ} (hq : q.Prime) (hx : 2 ≤ x) (hqx : Nat.primeCounting x + 1 < q) :
    1 / 2 ≤ E x q := by
  have : Fact q.Prime := ⟨hq⟩
  have hpi1 : 1 ≤ Nat.primeCounting x :=
    (by decide : 1 ≤ Nat.primeCounting 2).trans (Nat.monotone_primeCounting hx)
  have hbdd : BddAbove (Set.range fun a : (ZMod q)ˣ ↦
      |(primeCountingMod x q a : ℝ) - (Nat.primeCounting x : ℝ) / (q.totient : ℝ)|) :=
    (Set.finite_range _).bddAbove
  set m : ℝ := (Nat.primeCounting x : ℝ) / (q.totient : ℝ) with hm
  -- the class of `2` contains a prime
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (by omega)
  have h2 : 1 ≤ primeCountingMod x q (ZMod.unitOfCoprime 2 hcop) := by
    rw [primeCountingMod, Nat.succ_le_iff, card_pos]
    exact ⟨2, mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hx, Nat.prime_two⟩, rfl⟩⟩
  -- some reduced class contains no prime
  obtain ⟨u, hu⟩ : ∃ u : (ZMod q)ˣ, primeCountingMod x q u = 0 := by
    by_contra hne
    push Not at hne
    have hsub : (univ : Finset (ZMod q)ˣ).image Units.val ⊆
        (Nat.primesLE x).image (Nat.cast : ℕ → ZMod q) := by
      intro a ha
      obtain ⟨u, -, rfl⟩ := mem_image.1 ha
      obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero (hne u))
      rw [mem_filter] at hp
      exact mem_image.2 ⟨p, hp.1, hp.2⟩
    have hcard := (card_le_card hsub).trans card_image_le
    rw [card_image_of_injective _ Units.val_injective, card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime hq, Nat.primesLE_card_eq_primeCounting] at hcard
    omega
  rcases le_or_gt m (1 / 2) with hle | hgt
  · refine le_trans ?_ (le_ciSup hbdd (ZMod.unitOfCoprime 2 hcop))
    have : (1 : ℝ) ≤ primeCountingMod x q (ZMod.unitOfCoprime 2 hcop) := by exact_mod_cast h2
    exact (le_abs_self _).trans' (by linarith)
  · refine le_trans ?_ (le_ciSup hbdd u)
    simp only [hu, Nat.cast_zero, zero_sub, abs_neg]
    exact (le_abs_self _).trans' hgt.le
