-- Prove2me | solution 1 for MonoidProdQ.proposition_19
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:04:39.941829+00:00
-- url     : https://prove2.me/submissions/b19ab1a5-395c-4e1a-83de-4d7d8a34be46

import Definitions.hex_5c.hex_61.Def_MonoidProdQ_IsAperiodic
import Definitions.hex_9a.hex_62.Def_MonoidProdQ_IsJTrivial
import Definitions.hex_f6.hex_e0.Def_MonoidProdQ_IsRTrivial
import Definitions.hex_3f.hex_ec.Def_MonoidProdQ_IsLTrivial

set_option autoImplicit false
open MonoidProdQ

private theorem a179_mutual_mul_eq {M : Type*} [CommMonoid M]
    (hM : IsAperiodic M) (x y a b : M) (hx : x = y * a) (hy : y = x * b) : x = y := by
  obtain ⟨k, hk, hka⟩ := hM a
  have hfix : y * (a * b) = y := by
    rw [← mul_assoc, ← hx, ← hy]
  have hpow (n : ℕ) : y * (a * b) ^ n = y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, hfix]
  calc
    x = y * a := hx
    _ = (y * (a * b) ^ k) * a := by rw [hpow k]
    _ = y * (a ^ (k + 1) * b ^ k) := by
      rw [mul_pow, pow_succ]
      ac_rfl
    _ = y * (a ^ k * b ^ k) := by rw [← hka]
    _ = y * (a * b) ^ k := by rw [mul_pow]
    _ = y := hpow k

theorem solution {M : Type*} [CommMonoid M] [Finite M] (hM : IsAperiodic M) :
    IsJTrivial M ∧ IsRTrivial M ∧ IsLTrivial M := by
  constructor
  · intro x y hxy
    have hx : x ∈ Set.range (fun p : M × M => p.1 * y * p.2) := by
      rw [← hxy]
      exact ⟨(1, 1), by simp⟩
    have hy : y ∈ Set.range (fun p : M × M => p.1 * x * p.2) := by
      rw [hxy]
      exact ⟨(1, 1), by simp⟩
    obtain ⟨⟨a, b⟩, hab⟩ := hx
    obtain ⟨⟨c, d⟩, hcd⟩ := hy
    apply a179_mutual_mul_eq hM x y (a * b) (c * d)
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using hab.symm
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using hcd.symm
  constructor
  · intro x y hxy
    have hx : x ∈ Set.range (fun s : M => y * s) := by
      rw [← hxy]
      exact ⟨1, by simp⟩
    have hy : y ∈ Set.range (fun s : M => x * s) := by
      rw [hxy]
      exact ⟨1, by simp⟩
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact a179_mutual_mul_eq hM x y a b ha.symm hb.symm
  · intro x y hxy
    have hx : x ∈ Set.range (fun s : M => s * y) := by
      rw [← hxy]
      exact ⟨1, by simp⟩
    have hy : y ∈ Set.range (fun s : M => s * x) := by
      rw [hxy]
      exact ⟨1, by simp⟩
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    apply a179_mutual_mul_eq hM x y a b
    · simpa only [mul_comm] using ha.symm
    · simpa only [mul_comm] using hb.symm
