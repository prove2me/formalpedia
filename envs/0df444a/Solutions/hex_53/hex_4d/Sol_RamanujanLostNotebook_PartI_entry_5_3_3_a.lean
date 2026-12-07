-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_3_3_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:15:09.648626+00:00
-- url     : https://prove2.me/submissions/9abd34fd-6ab3-4430-9b43-92c60ae58609

import Definitions.hex_24.hex_de.Def_RamanujanLostNotebook_PartI_ch05_ch05A
import Definitions.hex_dc.hex_54.Def_RamanujanLostNotebook_PartI_ch05_ch05AInt
import Definitions.hex_e1.hex_a6.Def_RamanujanLostNotebook_PartI_ch05_ch05Gaussian
import Definitions.hex_a9.hex_e8.Def_RNotes_PartI_Chapter05_Entry_5_3_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_3_3_a`

Title: Primitive-root identity for finite Gaussian sums.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.3.3, p. 136, eq. (5.3.11).
Follows from: `RNotes.PartI.Chapter05.Entry_5_3_3.entry_5_3_3_eq11`. Entry_5_3_3.lean proves (5.3.11) `Aint q a (n-1) + a * Aint q (a*q) (n-3) = 1` for q a primitive nth root, n>0; same statement as the node (the file docstring still says 'left as sorry' but the theorem has a full proof and the file has no sorry). Confidence high.
Difference: rnote `Entry_5_3_1.Aint q a n` has the arguments (q, a); the platform `ch05AInt a q n` has (a, q). Same conventions A_(-1)=1, A_(-2)=0 and same finite sum over j in range((n+1)/2+1).
Difference: The Gaussian coefficient differs in form: platform `ch05Gaussian` uses [n+1,k+1] = [n,k] + q^(k+1)[n,k+1]; rnote uses `RNotesQseries.gaussianBinom` (q-Pascal with the other recursion). They agree by induction (see the private `e532_gaussian` in RNotes/P2M/PartI/entry_5_3_2.lean, via `PartI.Ch03.gaussianBinom_pascal_alt`); no exported equality lemma.
Difference: The rnote statement has the same hypotheses (0 < n, IsPrimitiveRoot q n, a arbitrary complex); no extra conjuncts.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI

/-- The platform Gaussian polynomial agrees with the source polynomial,
including above-diagonal indices and the primitive-root cases. -/
private theorem e533a_gaussian (q : ℂ) (m k : ℕ) :
    ch05Gaussian q m k = RNotesQseries.gaussianBinom q m k := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp only [ch05Gaussian,
      RNotesQseries.gaussianBinom_zero_right,
      RNotesQseries.gaussianBinom_zero_left_succ]
  | succ m ih =>
    cases k with
    | zero =>
      simp only [ch05Gaussian, RNotesQseries.gaussianBinom_zero_right]
    | succ k =>
      simp only [ch05Gaussian, ih]
      by_cases hk : k ≤ m
      · rw [RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt q m k hk]
        exact add_comm _ _
      · have h0 : RNotesQseries.gaussianBinom q m k = 0 :=
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
        have h1 : RNotesQseries.gaussianBinom q m (k + 1) = 0 :=
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
        have h2 : RNotesQseries.gaussianBinom q (m + 1) (k + 1) = 0 :=
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
        simp only [h0, h1, h2, mul_zero, add_zero]

/-- Reconciliation of source `A` and platform `ch05A`. -/
private theorem e533a_A (a q : ℂ) (m : ℕ) :
    ch05A a q m = RNotes.PartI.Chapter05.Entry_5_3_1.A q a m := by
  simp only [ch05A, RNotes.PartI.Chapter05.Entry_5_3_1.A, e533a_gaussian]

/-- Integer-index reconciliation, including the special indices -1 and -2. -/
private theorem e533a_AInt (a q : ℂ) (m : ℤ) :
    ch05AInt a q m = RNotes.PartI.Chapter05.Entry_5_3_1.Aint q a m := by
  simp only [ch05AInt, RNotes.PartI.Chapter05.Entry_5_3_1.Aint, e533a_A]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (n : ℕ) (hn : 0 < n) (a q : ℂ) (hq : IsPrimitiveRoot q n) :
    ch05AInt a q ((n : ℤ) - 1) + a * ch05AInt (a * q) q ((n : ℤ) - 3) = 1 := by
  rw [e533a_AInt, e533a_AInt]
  exact RNotes.PartI.Chapter05.Entry_5_3_3.entry_5_3_3_eq11 n hn q a hq
