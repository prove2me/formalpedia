-- Prove2me | solution 1 for ScatPoly.Construction.proposition_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:27:15.965239+00:00
-- url     : https://prove2.me/submissions/759876ec-c674-491b-abca-b3b69f739f86

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model
import Definitions.hex_44.hex_1b.Def_ScatPoly_Construction_Model
import Theorems.hex_5f.hex_c5.Thm_ScatPoly_Construction_proposition_3_2

open ScatPoly.Construction in
theorem solution (F : Type*) [Field F] [Fintype F] (p r t q : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) (hr : 0 < r) (hq : q = p ^ r) (ht : 3 ≤ t)
    (hcard : Fintype.card F = q ^ (2 * t))
    (h : F) (hh : h ^ (q ^ t + 1) = -1)
    (u v a : F) (hu0 : u ≠ 0) (hu : Lmap q t h u = 0) (hv0 : v ≠ 0) (hv : Mmap q t h v = 0) :
    (Rmap q t h a = 0 ↔ Lmap q t h (a * v) = 0) ∧
    (Lmap q t h (a * v) = 0 ↔ a * Mmap q t h u ∈ Set.range (Lmap q t h)) := by
  obtain ⟨fr, hfr⟩ : ∃ fr : ℕ → F →+* F, ∀ k, fr k = iterateFrobenius F p (r * k) :=
    ⟨_, fun _ => rfl⟩
  have fr_apply : ∀ k x, fr k x = x ^ q ^ k := by
    intro k x; rw [hfr, iterateFrobenius_def, hq, pow_mul]
  have fr_comp : ∀ i j x, fr i (fr j x) = fr (i + j) x := by
    intro i j x; rw [fr_apply, fr_apply, fr_apply, ← pow_mul, ← pow_add, add_comm j i]
  have fr_per : ∀ x, fr (2 * t) x = x := by
    intro x; rw [fr_apply, ← hcard]; exact FiniteField.pow_card x
  obtain ⟨s, hs⟩ : ∃ s : F →+* F, s = fr 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : F →+* F, c = fr t := ⟨_, rfl⟩
  obtain ⟨si, hsi⟩ : ∃ si : F →+* F, si = fr (2 * t - 1) := ⟨_, rfl⟩
  have hssi : ∀ x, s (si x) = x := by
    intro x; rw [hs, hsi, fr_comp, show 1 + (2 * t - 1) = 2 * t by omega, fr_per]
  have hsis : ∀ x, si (s x) = x := by
    intro x; rw [hs, hsi, fr_comp, show 2 * t - 1 + 1 = 2 * t by omega, fr_per]
  have hcc : ∀ x, c (c x) = x := by
    intro x; rw [hc, fr_comp, show t + t = 2 * t by omega, fr_per]
  have hcs : ∀ x, c (s x) = s (c x) := by
    intro x; rw [hc, hs, fr_comp, fr_comp, add_comm]
  have hcsi : ∀ x, c (si x) = si (c x) := by
    intro x; rw [hc, hsi, fr_comp, fr_comp, add_comm]
  have hch : c h * h = -1 := by rw [hc, fr_apply, ← pow_succ]; exact hh
  have h0 : h ≠ 0 := by rintro rfl; simp at hch
  have h1 : s h ≠ 0 := (map_ne_zero s).2 h0
  have hm : si h ≠ 0 := (map_ne_zero si).2 h0
  have ch : c h = -1 / h := by field_simp; linear_combination hch
  have hnu : s h * si h ≠ 1 := by
    intro H
    apply (proposition_3_2 F p r t q hp hr hq (by omega) hcard h hh).1
    have H' := congrArg s H
    rw [map_mul, hssi, map_one] at H'
    rw [hs, fr_comp, fr_apply] at H'
    rw [pow_succ]; exact H'
  have two : (2 : F) ≠ 0 := by
    intro H2
    have H3 : ((2 : ℕ) : F) = 0 := by exact_mod_cast H2
    rw [CharP.cast_eq_zero_iff F p] at H3
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 H3
    subst this
    exact absurd hp (by decide)
  have sq (x : F) : s x = x ^ q := by rw [hs, fr_apply, pow_one]
  have ct (x : F) : c x = x ^ q ^ t := by rw [hc, fr_apply]
  have prev (x : F) : c (si x) = x ^ q ^ (t - 1) := by
    rw [hc, hsi, fr_comp, show t + (2 * t - 1) = (t - 1) + 2 * t by omega, ← fr_comp,
      fr_per, fr_apply]
  have succPow (x : F) : c (s x) = x ^ q ^ (t + 1) := by rw [hc, hs, fr_comp, fr_apply]
  have lastPow (x : F) : si x = x ^ q ^ (2 * t - 1) := by rw [hsi, fr_apply]
  have nextH : h ^ q ^ (t + 1) = -1 / s h := by
    rw [← succPow h, hcs, ch, map_div₀, map_neg, map_one]
  let A := h * si h
  let B := s h / h
  let D := s h * si h
  obtain ⟨K, hK⟩ : ∃ K : F, K = s h * h := ⟨_, rfl⟩
  let f := si h / h
  have hAB : A * B = D := by dsimp [A, B, D]; field_simp [h0] <;> ring
  have hKf : K * f = D := by rw [hK]; dsimp [f, D]; field_simp [h0] <;> ring
  have hD0 : D ≠ 0 := mul_ne_zero h1 hm
  have hD1 : 1 - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hnu)
  have hLout (x : F) : Lmap q t h x = s x + K * c (s x) := by
    rw [Lmap, ← sq x, nextH, ← succPow x]
    rw [hK]; field_simp [h1] <;> ring
  have hMout (x : F) : Mmap q t h x = c (si x) + h / si h * si x := by
    rw [Mmap, ← prev x, ← lastPow h, ← lastPow x]
  have kerL (x : F) : Lmap q t h x = 0 ↔ x + A * c x = 0 := by
    have hx : Lmap q t h x = s (x + A * c x) := by
      rw [hLout]; simp only [hK, A, map_add, map_mul, hssi, hcs]
    rw [hx, map_eq_zero_iff s (RingHom.injective s)]
  have kerM (x : F) : Mmap q t h x = 0 ↔ c x + B * x = 0 := by
    have hx : Mmap q t h x = si (c x + B * x) := by
      rw [hMout]; simp only [B, map_add, map_mul, map_div₀, hsis, hcsi]
    rw [hx, map_eq_zero_iff si (RingHom.injective si)]
  have hMu : Mmap q t h u ≠ 0 := by
    intro hMu0
    have hlu := (kerL u).mp hu
    have hmu := (kerM u).mp hMu0
    have hz : (1 - D) * u = 0 := by
      rw [← hAB]
      linear_combination hlu - A * hmu
    exact hu0 ((mul_eq_zero.mp hz).resolve_left hD1)
  -- The three conditions reduce to a = D * c a.
  have hR : Rmap q t h a = 0 ↔ a = D * c a := by
    have hRa : Rmap q t h a = (D * c a - a) / D := by
      rw [Rmap, ← ct a, ← prev h, ← sq h, hcsi, ch, map_div₀, map_neg, map_one]
      dsimp [D]; field_simp [h1, hm] <;> ring
    rw [hRa, div_eq_zero_iff]
    simpa only [hD0, or_false, sub_eq_zero] using
      (eq_comm : D * c a = a ↔ a = D * c a)
  have hLv : Lmap q t h (a * v) = 0 ↔ a = D * c a := by
    have hmv := (kerM v).mp hv
    have hcv : c v = -(B * v) := by linear_combination hmv
    rw [kerL, map_mul, hcv]
    have factor : a * v + A * (c a * -(B * v)) = (a - D * c a) * v := by
      rw [← hAB]; ring
    rw [factor, mul_eq_zero]
    simp only [hv0, or_false, sub_eq_zero]
  -- K * c is an involution; averaging gives an explicit preimage under L.
  have hKK : K * c K = 1 := by
    simp only [hK, map_mul, hcs, ch, map_div₀, map_neg, map_one]
    field_simp [h0, h1] <;> ring
  have rangeL (z : F) : z ∈ Set.range (Lmap q t h) ↔ K * c z = z := by
    constructor
    · rintro ⟨x, rfl⟩
      rw [hLout]
      simp only [map_add, map_mul, hcc]
      linear_combination s x * hKK
    · intro hz
      refine ⟨si (z / 2), ?_⟩
      have ctwo : c (2 : F) = 2 := by
        rw [← one_add_one_eq_two, map_add, map_one]
      rw [hLout, hssi, map_div₀, ctwo]
      calc
        z / 2 + K * (c z / 2) = (z + K * c z) / 2 := by ring
        _ = z := by rw [hz]; field_simp [two] <;> ring
  have eigenM (x : F) : c (Mmap q t h x) = f * Mmap q t h x := by
    rw [hMout]
    simp only [f, map_add, map_mul, map_div₀, hcc, hcsi, ch, map_neg, map_one]
    field_simp [h0, hm] <;> ring
  have hImage : a * Mmap q t h u ∈ Set.range (Lmap q t h) ↔ a = D * c a := by
    rw [rangeL, map_mul, eigenM]
    have factor : K * (c a * (f * Mmap q t h u)) = (D * c a) * Mmap q t h u := by
      rw [← hKf]; ring
    rw [factor]
    constructor
    · intro heq
      exact (mul_right_cancel₀ hMu heq).symm
    · intro heq
      exact congrArg (fun b : F => b * Mmap q t h u) heq.symm
  exact ⟨hR.trans hLv.symm, hLv.trans hImage.symm⟩
