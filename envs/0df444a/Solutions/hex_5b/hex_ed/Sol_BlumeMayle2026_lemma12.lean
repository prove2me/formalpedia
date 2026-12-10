-- Prove2me | solution 1 for BlumeMayle2026.lemma12
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:34:55.439016+00:00
-- url     : https://prove2.me/submissions/c07615dc-6418-48eb-a6c3-6dd682d2f70b

import Mathlib

theorem solution (b c d e f : ℤ) (hb : Even b) (hc : Even c) (hd : Even d) (he : Even e)
    (hf : Even f) (h1 : d + e = b + c + f) (h2 : d * e = b * c + b * f + c * f) :
    32 ∣ b * c * f := by
  obtain ⟨B, rfl⟩ := hb
  obtain ⟨C, rfl⟩ := hc
  obtain ⟨D, rfl⟩ := hd
  obtain ⟨E, rfl⟩ := he
  obtain ⟨F, rfl⟩ := hf
  have h1' : D + E = B + C + F := by omega
  have h2' : D * E = B * C + B * F + C * F := by linarith
  -- b * c * f = 8 * (B * C * F), so 4 ∣ B * C * F suffices: a finite check on residues mod 4.
  have key : ∀ B C F D E : ZMod 4,
      D + E = B + C + F → D * E = B * C + B * F + C * F → B * C * F = 0 := by decide
  have h4 : (4 : ℤ) ∣ B * C * F := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp ?_
    exact_mod_cast key B C F D E (mod_cast congrArg (Int.cast : ℤ → ZMod 4) h1')
      (mod_cast congrArg (Int.cast : ℤ → ZMod 4) h2')
  obtain ⟨k, hk⟩ := h4
  exact ⟨k, by linear_combination 8 * hk⟩
