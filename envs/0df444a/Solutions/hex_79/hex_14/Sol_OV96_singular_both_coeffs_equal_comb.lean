-- Prove2me | solution 1 for OV96.singular_both_coeffs_equal_comb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:17:44.190534+00:00
-- url     : https://prove2.me/submissions/541af7b7-cb8b-483f-ac97-be019a2221f0

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_01.hex_1a.Thm_OV96_choose_symm

open OV96

theorem solution (p q : Nat) :
    (choose (p + q + 1) (p + 1) + choose (p + q + 1) (q + 1) = choose (p + q + 2) (p + 1)) ∧
    (choose (p + q + 1) p + choose (p + q + 1) q = choose (p + q + 2) (p + 1)) := by
  have h1 : choose (p + q + 1) (q + 1) = choose (p + q + 1) p := by
    have hs := choose_symm (p + q + 1) (q + 1) (by omega)
    have heq : p + q + 1 - (q + 1) = p := by omega
    rw [heq] at hs; exact hs
  have h2 : choose (p + q + 1) q = choose (p + q + 1) (p + 1) := by
    have hs := choose_symm (p + q + 1) q (by omega)
    have heq : p + q + 1 - q = p + 1 := by omega
    rw [heq] at hs; exact hs
  constructor
  · rw [h1]; simp only [choose]; omega
  · rw [h2]; simp only [choose]
