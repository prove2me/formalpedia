-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:45:11.696138+00:00
-- url     : https://prove2.me/submissions/61f3a887-0cd5-414d-8d3e-e6b7b1b0db24

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_71.hex_70.Def_RNotes_PartI_Chapter17_Entry_17_3_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_2`

Title: Degree-4 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.2, p. 385.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_2.entry_17_3_2` (module `RNotes.PartI.Chapter17.Entry_17_3_2`), which proves statement `RNotes.PartI.Chapter17.e17302` of `RNotes.PartI.Chapter17.Statements` for all real parameters.
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: rnote writes rp x r, a definitional alias of Real.rpow x r. The equation is otherwise the same.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 4 a b) :
    ((1 - (Real.rpow (1 - a) (1 / 4 : ℝ))) * (1 - (Real.rpow b (1 / 4 : ℝ)))) = (2 * (Real.rpow (b * (1 - a)) (1 / 4 : ℝ))) := by
  have hratio : (4 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    change ((4 : ℕ) : ℝ) * RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b at hdegree
    simpa only [Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ (4 : ℕ) := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hdeg : RNotes.PartI.Chapter17.Degree 4 a b :=
    ⟨ha0, ha1, hb0, hb1, hnome⟩
  exact RNotes.PartI.Chapter17.Entry_17_3_2.entry_17_3_2 a b hdeg
