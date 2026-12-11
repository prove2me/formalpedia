-- Prove2me | solution 1 for OV96.allGeOne_eraseAt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:15:05.647135+00:00
-- url     : https://prove2.me/submissions/9bcf808c-60a3-4f90-ad12-7cad8b11b604

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (k : Nat) (xs : List Int) (h : allGeOne xs) :
    allGeOne (eraseAt k xs) := by
  induction xs generalizing k with
  | nil => cases k <;> simp only [eraseAt, allGeOne]
  | cons x tl ih =>
    cases k with
    | zero => exact h.2
    | succ k' => exact ⟨h.1, ih k' h.2⟩
