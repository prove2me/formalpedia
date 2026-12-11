-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_1_p07
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:47:14.669238+00:00
-- url     : https://prove2.me/submissions/6a04d55c-9f83-4f80-b22c-bf3192091813

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_c1.hex_88.Def_RNotes_P2M_PartI_entry_1_9_1_core_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_1_p07`

Title: U1, V1 dissection component 7.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.1, p. 40, eq. (1.9.7).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (((2 * ((Complex.exp (((Real.log q : ℂ) / 5))) ^ 4)) * (ramanujanTheta ((-(q : ℂ))) ((-((q : ℂ) ^ 9))))) / (thetaPhi ((-((q : ℂ) ^ 5))))) = ((((-((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2) - 3)) - (ch1SquareRoot ((((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 4) - (2 * (((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2))) + 5)))) / 2) / (ch1R ((Real.log q : ℂ)))) := by
  have hVc := e191c_V_cast q h0 h1
  have hR := e182_R_bridge q h0 h1
  have hA := e191c_A_cast q h0 h1
  have hL8 := e191c_L8 q h0 h1
  have hL9 := e191c_L9 q h0 h1
  have hE1 := e191c_E1 q h0 h1
  have hu0 : RNotes.PartI.Chapter02.R q ≠ 0 :=
    ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1)
  have hk1p : 1 + RNotes.PartI.Chapter02.T1RRAnalytic.k q ≠ 0 := by
    have := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1; linarith
  have hk2ne : 1 - (RNotes.PartI.Chapter02.T1RRAnalytic.k q)^2 ≠ 0 := by
    have hk0 := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
    have hk1' := RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
    nlinarith [sq_nonneg (RNotes.PartI.Chapter02.T1RRAnalytic.k q)]
  have hDnonneg : 0 ≤ (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^4 -
      2 * (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 + 5 := by
    nlinarith [sq_nonneg ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 1)]
  have hS1 : (-((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 3) -
      Real.sqrt ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^4 -
        2 * (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 + 5)) / 2 =
      2 * RNotes.PartI.Chapter02.T1RRAnalytic.k q /
        (1 + RNotes.PartI.Chapter02.T1RRAnalytic.k q) := by
    rw [hL9, hE1]
    field_simp [hk1p, hk2ne] <;> ring
  have hreal : (1 + RNotes.PartI.Chapter02.Entry_2_5_1.s1 q) *
      RNotes.PartI.Chapter02.R (q^4) =
      (-((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 3) -
        Real.sqrt ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^4 -
          2 * (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 + 5)) / 2 /
        RNotes.PartI.Chapter02.R q := by
    rw [hL8, hS1]
    field_simp [hu0, hk1p] <;> ring
  rw [← hVc, hR, ← hA, e191c_sqrt_poly _ hDnonneg]
  push_cast
  exact_mod_cast hreal
