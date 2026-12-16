-- Prove2me | solution 1 for Sublemma.MO.mo_332885
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:32:17.121553+00:00
-- url     : https://prove2.me/submissions/32f956b2-ca99-44ae-ad77-07a515639927

import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution : (∃ z : ℤ√2, z = ⟨1, 1⟩ ∧ Zsqrtd.norm z = -1) ∧
    (∀ z : ℤ√3, Zsqrtd.norm z ≠ -1) := by
  constructor
  · exact ⟨⟨1, 1⟩, rfl, by decide⟩
  · intro z h
    rw [Zsqrtd.norm_def] at h
    have e : 3 * z.im * z.im = 3 * (z.im * z.im) := by ring
    rw [e] at h
    have h3 : (z.re * z.re) % 3 = 2 := by omega
    have hc : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
    rcases hc with hc | hc | hc <;> simp [Int.mul_emod, hc] at h3
