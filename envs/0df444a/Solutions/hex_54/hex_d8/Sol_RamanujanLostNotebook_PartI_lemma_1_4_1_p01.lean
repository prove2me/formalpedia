-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_1_4_1_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:49:38.224748+00:00
-- url     : https://prove2.me/submissions/a4905b43-cf71-4262-acc4-b1b773b94c75

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_1b.hex_0b.Def_RNotes_P2M_PartI_entry_1_4_1_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_1_4_1_p01`

Title: Golden-ratio theta dissection, alpha.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.4.1, p. 22, eq. (1.4.5).
Follows from: the theta dissection `theta_dissection_alpha` and the Jacobi-product
evaluation `theta_dissection_alpha_prod` in `entry_1_4_1_aux.lean`.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (ht : t.re < 0) :
    ((ramanujanTheta ((-((Complex.exp (t)) ^ 2))) ((-((Complex.exp (t)) ^ 3)))) - (((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp ((t / 5)))) * (ramanujanTheta ((-(Complex.exp (t)))) ((-((Complex.exp (t)) ^ 4)))))) = ((ramanujanTheta ((-((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 5))) ^ 2))) (((-((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 5))) ^ 3)) * (Complex.exp ((t / 5)))))) / (1 - ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) /
        5))) ^ 2))) := by
  have hbridge : RamanujanLostNotebook.PartI.ramanujanTheta = RNotes.ramanujanTheta := rfl
  rw [hbridge]
  have hα : (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) = alpha := rfl
  have hζ : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5) = zeta := rfl
  rw [hα, hζ]
  have h := theta_dissection_alpha t ht
  have hx : ‖Complex.exp (t/5)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp
    linarith
  have hx0 : Complex.exp (t/5) ≠ 0 := Complex.exp_ne_zero _
  have hp := theta_dissection_alpha_prod (Complex.exp (t/5)) hx hx0
  have hne : (1 - zeta^2) ≠ 0 := by
    rw [sub_ne_zero]
    exact (zeta_primitive.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)).symm
  rw [h, hp, mul_div_cancel_left₀ _ hne]
