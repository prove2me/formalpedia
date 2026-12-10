-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_4_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T03:59:38.645486+00:00
-- url     : https://prove2.me/submissions/33f688b5-df16-46e0-8719-d467b3755d3b

import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_4_1_c`

Title: Special cubic value c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.4.1, p. 100, eq. (3.4.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    (ch03CubicConverges ((ch03SignedRoot (Real.exp ((-2) * Real.pi))) : ℂ)) ∧
    (ch03CubicReal (Real.exp (-2 * Real.pi)) = (-(1 + Real.sqrt 3) + Real.sqrt (6 * Real.sqrt 3)) / 4) := by
  have hroot : ch03SignedRoot (Real.exp ((-2) * Real.pi)) = Real.exp (-(2 * Real.pi)/3) := by
    have := (signed_root_exp (c := 2*Real.pi) (by positivity)).1
    simpa [show (-2) * Real.pi = -(2 * Real.pi) by ring] using this
  have hnorm : ‖(ch03SignedRoot (Real.exp ((-2) * Real.pi)) : ℂ)‖ < 1 := by
    rw [hroot]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  exact ⟨(entry_3_3_1_a _ hnorm).1, cubic_exp_two_pi_value⟩
