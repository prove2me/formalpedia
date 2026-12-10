-- Prove2me | solution 1 for BlumeMayle2026.lemma6
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:33:50.632438+00:00
-- url     : https://prove2.me/submissions/07d7abe2-3393-4b1a-a553-f49e038ce47a

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Theorems.hex_03.hex_0f.Thm_BlumeMayle2026_lemma10
import Mathlib

open BlumeMayle2026

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem two_sub_mul_eq_zero {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (h : Even (a * b * c)) : ((2 : ℤ) - a) * (2 - b) * (2 - c) = 0 := by
  simp only [Nat.even_mul, ha.even_iff, hb.even_iff, hc.even_iff] at h
  rcases h with (rfl | rfl) | rfl <;> simp

theorem solution {n h : ℕ} (hh : 0 < h) (hn : IsProdThreeDistinctPrimes n)
    (hnh : IsProdThreeDistinctPrimes (n + h)) (hev : Even n) (hev' : Even (n + h)) :
    ¬ Jump n h := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, rfl⟩ := hn
  obtain ⟨s, t, u, hs, ht, hu, hst, hsu, htu, he⟩ := hnh
  rw [lemma10 hp hq hr hpq hpr hqr hs ht hu hst hsu htu rfl he]
  rintro ⟨e1, e2⟩
  rw [he] at hev'
  have k1 := two_sub_mul_eq_zero hp hq hr hev
  have k2 := two_sub_mul_eq_zero hs ht hu hev'
  zify at e1 e2 he
  -- Expanding `k1`, `k2`: equal first and second symmetric functions force equal products.
  have : (h : ℤ) = 0 := by linarith
  omega
