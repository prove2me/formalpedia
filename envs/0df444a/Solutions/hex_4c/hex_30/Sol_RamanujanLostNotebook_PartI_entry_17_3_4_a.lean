-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_4_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:46:46.287706+00:00
-- url     : https://prove2.me/submissions/ab4e3dd9-e221-46ec-b6b4-812c9e653211

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_6c.hex_bf.Def_RNotes_PartI_Chapter17_Entry_17_3_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_4_a`

Title: Degree-2 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.4, p. 385.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_4.entry_17_3_4` (module `RNotes.PartI.Chapter17.Entry_17_3_4`), which proves statement `RNotes.PartI.Chapter17.e17304` of `RNotes.PartI.Chapter17.Statements` for all real parameters. This node is the first conjunct of e17304: (1/2) * m^2 = (1 + sqrt b) / (1 + sqrt (1 - a)).
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: rnote takes the multiplier as a variable m with hypothesis Multiplier a b m (m = K a / K b); the node defines m := ch17K a / ch17K b, so instantiate m with that value.
Difference: rnote writes (1/2) * m^2, the node m^2 / 2.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 2 a b) :
    let m : ℝ := ch17K a / ch17K b;
    ((m ^ 2) / 2) = ((1 + (Real.sqrt b)) / (1 + (Real.sqrt (1 - a)))) := by
  have hratio : (2 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    change ((2 : ℕ) : ℝ) * RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b at hdegree
    simpa only [Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ (2 : ℕ) := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hdeg : RNotes.PartI.Chapter17.Degree 2 a b :=
    ⟨ha0, ha1, hb0, hb1, hnome⟩
  let m : ℝ := ch17K a / ch17K b
  have hm : RNotes.PartI.Chapter17.Multiplier a b m := by
    rfl
  have h := RNotes.PartI.Chapter17.Entry_17_3_4.entry_17_3_4 a b m
  unfold RNotes.PartI.Chapter17.e17304 at h
  change m ^ 2 / 2 = (1 + Real.sqrt b) / (1 + Real.sqrt (1 - a))
  calc
    m ^ 2 / 2 = (1 / 2 : ℝ) * m ^ 2 := by ring
    _ = _ := (h ⟨hdeg, hm⟩).1
