-- Prove2me | solution 1 for N4Code.gY2_or_gY3_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:50.508407+00:00
-- url     : https://prove2.me/submissions/278d1ec0-eeca-45e9-8092-e22bf10243c1

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n)
    (h1 : dO (flipBit t y) ≤ dO y + 1) (h2 : dO y ≤ dO (flipBit t y) + 1)
    (h3 : dP (flipBit t y) ≤ dP y + 1) (h4 : dP y ≤ dP (flipBit t y) + 1) :
    (gY2 dO dP t y ∨ gY3 dO dP t y) ↔ dO y > min (dP y) (dP (flipBit t y)) := by
  constructor
  · intro hy
    rcases hy with hy | hy
    · rcases hy with hy | hy
      · rcases hy with ⟨ha, hb⟩
        rw [min_eq_left ha]
        exact hb
      · rcases hy with ⟨ha, hb, hc⟩
        rw [min_eq_right (le_of_lt ha)]
        omega
    · rcases hy with ⟨ha, hb, hc⟩
      rw [min_eq_right (le_of_lt hb)]
      exact lt_of_lt_of_eq hb hc
  · intro h
    have hgt : min (dP y) (dP (flipBit t y)) < dO y := h
    by_cases hcmp : dP y < dP (flipBit t y)
    · have hdP : dP y < dO y := by
        rw [min_eq_left (le_of_lt hcmp)] at hgt
        exact hgt
      exact Or.inl (Or.inl ⟨le_of_lt hcmp, hdP⟩)
    · have hdPp_le : dP (flipBit t y) ≤ dP y := le_of_not_gt hcmp
      by_cases heq : dP (flipBit t y) = dP y
      · have hdP : dP y < dO y := by
          rw [heq] at hgt
          simpa using hgt
        exact Or.inl (Or.inl ⟨le_of_eq heq.symm, hdP⟩)
      · have hdPp_lt : dP (flipBit t y) < dP y := lt_of_le_of_ne hdPp_le heq
        have hdPp_lt_dO : dP (flipBit t y) < dO y := by
          rw [min_eq_right (le_of_lt hdPp_lt)] at hgt
          exact hgt
        by_cases hop : dO (flipBit t y) ≤ dP (flipBit t y)
        · have hdOp_eq : dO (flipBit t y) = dP (flipBit t y) := by omega
          have hdP_eq : dP y = dO y := by omega
          exact Or.inr ⟨hdOp_eq.symm, hdPp_lt, hdP_eq⟩
        · have hdP_le_dO : dP y ≤ dO y := by omega
          have hdP_le_dOp : dP y ≤ dO (flipBit t y) := by omega
          exact Or.inl (Or.inr ⟨hdPp_lt, hdP_le_dO, hdP_le_dOp⟩)
end N4Code
