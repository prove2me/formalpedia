-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_3_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:53:14.439777+00:00
-- url     : https://prove2.me/submissions/6b61e8b0-b96d-4f92-a899-56f53cbb04cf

import Definitions.hex_24.hex_de.Def_RamanujanLostNotebook_PartI_ch05_ch05A
import Definitions.hex_dc.hex_54.Def_RamanujanLostNotebook_PartI_ch05_ch05AInt
import Definitions.hex_e1.hex_a6.Def_RamanujanLostNotebook_PartI_ch05_ch05Gaussian
import Definitions.hex_da.hex_c9.Def_RNotes_PartI_Chapter05_Entry_5_3_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_3_1_b`

Title: Shift recurrence of finite Gaussian sums.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.3.1, p. 134, eq. (ii).
Follows from: `RNotes.PartI.Chapter05.Entry_5_3_1.entry_5_3_1_ii` (part (ii) of the entry; the combined `RNotes.PartI.Chapter05.Entry_5_3_1.entry_5_3_1` carries a cfDefined hypothesis needed only for part (iv), so use the part theorem); no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: ch05AInt a q n vs rnote `RNotes.PartI.Chapter05.Entry_5_3_1.Aint q a n` (arguments a, q swapped); same conventions A_(-1)=1, A_(-2)=0 and same finite sum, but the Gaussian coefficient differs in form: platform ch05Gaussian uses [n+1,k+1] = [n,k] + q^(k+1) [n,k+1], rnote uses RNotesQseries.gaussianBinom with [n+1,k+1] = [n,k+1] + q^(n-k) [n,k]. rnote's private lemma `pascal_alt'` in Entry_5_3_1 (from `PartI.Ch03.gaussianBinom_pascal_alt`) gives the platform
recursion for gaussianBinom, so ch05Gaussian = gaussianBinom by induction; no such equality lemma is exported (unchecked).
Difference: argument order (a q n) vs rnote (q a n).
Difference: rnote is stated over any commutative ring (field for the value form); the node is over ℂ.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
private lemma entry_5_3_1_b_gaussian_eq (q : ℂ) (n k : ℕ) :
    ch05Gaussian q n k = RNotesQseries.gaussianBinom q n k := by
  induction n generalizing k with
  | zero =>
      cases k <;> simp only [ch05Gaussian,
        RNotesQseries.gaussianBinom_zero_right,
        RNotesQseries.gaussianBinom_zero_left_succ]
  | succ n ih =>
      cases k with
      | zero =>
          simp only [ch05Gaussian, RNotesQseries.gaussianBinom_zero_right]
      | succ k =>
          simp only [ch05Gaussian, ih]
          by_cases hk : k ≤ n
          · rw [RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt q n k hk]
            exact add_comm _ _
          · have h0 : RNotesQseries.gaussianBinom q n k = 0 :=
              RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
            have h1 : RNotesQseries.gaussianBinom q n (k + 1) = 0 :=
              RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
            have h2 : RNotesQseries.gaussianBinom q (n + 1) (k + 1) = 0 :=
              RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
            simp only [h0, h1, h2, mul_zero, add_zero]

private lemma entry_5_3_1_b_A_eq (a q : ℂ) (n : ℕ) :
    ch05A a q n = RNotes.PartI.Chapter05.Entry_5_3_1.A q a n := by
  simp only [ch05A, RNotes.PartI.Chapter05.Entry_5_3_1.A,
    entry_5_3_1_b_gaussian_eq]

private lemma entry_5_3_1_b_AInt_eq (a q : ℂ) (n : ℤ) :
    ch05AInt a q n = RNotes.PartI.Chapter05.Entry_5_3_1.Aint q a n := by
  simp only [ch05AInt, RNotes.PartI.Chapter05.Entry_5_3_1.Aint,
    entry_5_3_1_b_A_eq]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a q : ℂ) (n : ℕ) :
    ch05AInt a q (n : ℤ) = ch05AInt (a * q) q ((n : ℤ) - 1) +
      a * q * ch05AInt (a * q ^ 2) q ((n : ℤ) - 2) := by
  simpa only [entry_5_3_1_b_AInt_eq] using
    (RNotes.PartI.Chapter05.Entry_5_3_1.entry_5_3_1_ii q a n)
