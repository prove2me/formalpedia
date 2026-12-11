-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_7_2_p04
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:46:25.46658+00:00
-- url     : https://prove2.me/submissions/a5a4fb71-d2e9-413a-88b7-b6d1f1da218c

import Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Theorems.hex_af.hex_7a.Thm_RamanujanLostNotebook_PartI_entry_1_7_2_p03
import Definitions.hex_3b.hex_fb.Def_RNotes_P2M_PartI_entry_1_7_2_p03_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_7_2_p04`

Title: Golden-ratio product refinement 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.7.2, p. 30, eq. (iv).
Follows from: entry_1_7_2_p03 applied at -q, with (-q)^(1+2k) = -q^(1+2k) and (-q)^(2(1+2k)) = q^(2(1+2k)), so Q(-q;c;2,1) = Q(q;-c;2,1).
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology RNotes
open scoped BigOperators

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology RNotes
open scoped BigOperators
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => (1 + (-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) ∧
    (Multipliable (fun n : ℕ => (1 + (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) ∧
    (((thetaPsi ((q ^ 2))) - ((q * ((Real.sqrt 5 : ℝ) : ℂ)) * (thetaPsi ((q ^ 10))))) = ((eulerF ((q ^ 2))) / ((ch1QuadraticProduct (q) ((-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))) (2) (1)) * (ch1QuadraticProduct (q) ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) (2) (1)))))) := by
  have hnegq : ‖-q‖ < 1 := by rw [norm_neg]; exact hq
  have hp03 := entry_1_7_2_p03 (-q) hnegq
  have hmult1 : Multipliable (fun n : ℕ =>
      (1 + (-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) := by
    refine hp03.1.congr (fun n => ?_)
    rw [show (-q) ^ (1 + 2 * n) = - q ^ (1 + 2 * n) from Odd.neg_pow ⟨n, by ring⟩ q,
        show (-q) ^ (2 * (1 + 2 * n)) = q ^ (2 * (1 + 2 * n)) from Even.neg_pow ⟨1 + 2 * n, by ring⟩ q]
    ring
  have hmult2 : Multipliable (fun n : ℕ =>
      (1 + (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) := by
    refine hp03.2.1.congr (fun n => ?_)
    rw [show (-q) ^ (1 + 2 * n) = - q ^ (1 + 2 * n) from Odd.neg_pow ⟨n, by ring⟩ q,
        show (-q) ^ (2 * (1 + 2 * n)) = q ^ (2 * (1 + 2 * n)) from Even.neg_pow ⟨1 + 2 * n, by ring⟩ q]
    ring
  refine ⟨hmult1, hmult2, ?_⟩
  have hQneg : ∀ c : ℂ, ch1QuadraticProduct (-q) c 2 1 = ch1QuadraticProduct q (-c) 2 1 := by
    intro c
    rw [ch1QuadraticProduct, ch1QuadraticProduct]
    apply tprod_congr
    intro k
    rw [show (-q) ^ (1 + 2 * k) = - q ^ (1 + 2 * k) from Odd.neg_pow ⟨k, by ring⟩ q,
        show (-q) ^ (2 * (1 + 2 * k)) = q ^ (2 * (1 + 2 * k)) from Even.neg_pow ⟨1 + 2 * k, by ring⟩ q]
    ring
  have hid := hp03.2.2
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 10 = q ^ 10 by ring] at hid
  rw [hQneg (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ), hQneg (-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ))] at hid
  simp only [neg_neg] at hid
  rw [show thetaPsi (q ^ 2) + (-q) * ((Real.sqrt 5 : ℝ) : ℂ) * thetaPsi (q ^ 10) =
      thetaPsi (q ^ 2) - q * ((Real.sqrt 5 : ℝ) : ℂ) * thetaPsi (q ^ 10) by ring] at hid
  exact hid

