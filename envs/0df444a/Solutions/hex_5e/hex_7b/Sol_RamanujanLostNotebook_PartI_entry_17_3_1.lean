-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:43:47.21305+00:00
-- url     : https://prove2.me/submissions/2c334b4f-4b7b-4cbc-811f-b4f3a60e4b53

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_66.hex_e0.Def_RNotes_PartI_Chapter17_Entry_17_3_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_1`

Title: Degree-2 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.1, p. 385.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_1.entry_17_3_1` (module `RNotes.PartI.Chapter17.Entry_17_3_1`), which proves statement `RNotes.PartI.Chapter17.e17301` of `RNotes.PartI.Chapter17.Statements` for all real parameters.
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: none in the equation itself.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 2 a b) :
    ((1 - (Real.sqrt (1 - a))) * (1 - (Real.sqrt b))) = (2 * (Real.sqrt (b * (1 - a)))) := by
  have hratio : (2 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    simpa only [ch17Degree, ch17K, RNotes.PartI.Chapter17.K,
      Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ 2 := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hdeg : RNotes.PartI.Chapter17.Degree 2 a b :=
    ⟨ha0, ha1, hb0, hb1, hnome⟩
  exact RNotes.PartI.Chapter17.Entry_17_3_1.entry_17_3_1 a b hdeg
