-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_8_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T18:12:27.051941+00:00
-- url     : https://prove2.me/submissions/94f0bcc7-1ef9-4a16-aaf5-8000f98a7b87

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_cc.hex_70.Def_RamanujanLostNotebook_PartI_ch15_ch15R14
import Definitions.hex_c7.hex_16.Def_RamanujanLostNotebook_PartI_ch15_ch15V14
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_21.hex_c0.Def_RNotes_P2M_PartI_lemma_15_8_1_aux

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_8_1`

Title: Order-fourteen quotient relation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.8.1, p. 356, eq. (15.8.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ch15R14 q + 7 + 8 / ch15R14 q = ch15V14 q + 1 / ch15V14 q := by
  have hqabs : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hEulerF (x : ℂ) : eulerF x =
      RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643 x := by
    unfold eulerF qPochInf RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643
    apply tprod_congr
    intro n
    rw [pow_succ]
    ring
  have hF (d : ℕ) (hd : d ≠ 0) :
      ch15F (q^d) = RNotes.P2M.PartI.Lemma1581Aux.E (q^d) := by
    unfold ch15F RNotes.P2M.PartI.Lemma1581Aux.E
    rw [hEulerF]
    have h := RNotes.P2M.PartI.Lemma1581Aux.eulerDisk_eq_E (q^d) (by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg q) hqabs hd)
    simpa using congrArg Complex.re h
  have hmain := RNotes.P2M.PartI.Lemma1581Aux.degree3_euler q hq0 hq1
  have hqne : q ≠ 0 := hq0.ne'
  have hE1ne : RNotes.P2M.PartI.Lemma1581Aux.E q ≠ 0 := by
    simpa using RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 1 (by decide)
  have hE2ne : RNotes.P2M.PartI.Lemma1581Aux.E (q^2) ≠ 0 :=
    RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 2 (by decide)
  have hE7ne : RNotes.P2M.PartI.Lemma1581Aux.E (q^7) ≠ 0 :=
    RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 7 (by decide)
  have hE14ne : RNotes.P2M.PartI.Lemma1581Aux.E (q^14) ≠ 0 :=
    RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 14 (by decide)
  have hF0 : ch15F q = RNotes.P2M.PartI.Lemma1581Aux.E q := by
    simpa using hF 1 (by decide)
  unfold ch15R14 ch15V14
  rw [hF0, hF 2 (by decide), hF 7 (by decide), hF 14 (by decide)]
  field_simp [hqne, hE1ne, hE2ne, hE7ne, hE14ne]
  linear_combination hmain
