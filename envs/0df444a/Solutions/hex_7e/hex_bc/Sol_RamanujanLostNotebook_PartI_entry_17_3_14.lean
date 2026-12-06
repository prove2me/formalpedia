-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_14
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:09:09.10059+00:00
-- url     : https://prove2.me/submissions/bf0668ff-cbc8-406d-aff9-71378250daff

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_c4.hex_3a.Def_RNotes_PartI_Chapter17_Entry_17_3_14
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_14`

Title: Degree-7 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.14, p. 388.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_14.entry_17_3_14` (module `RNotes.PartI.Chapter17.Entry_17_3_14`), which proves statement `RNotes.PartI.Chapter17.e17314` of `RNotes.PartI.Chapter17.Statements` for all real parameters.
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: notation. rnote's A a b, B a b, C a b are the eighth roots rp (a*b) (1/8), rp ((1-a)*(1-b)) (1/8), rp (a*b*(1-a)*(1-b)) (1/8), and S a b is the node's S; the node's let-bound A, B, C are the radicands a*b, (1-a)*(1-b), A*B, so the radicand of C differs from rnote's only by reassociation.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 7 a b) :
    let A : ℝ := a * b;
    let B : ℝ := (1 - a) * (1 - b);
    let C : ℝ := A * B;
    let S : ℝ := Real.sqrt ((1 + Real.sqrt A + Real.sqrt B) / 2);
    S = (((Real.rpow A (1 / 8 : ℝ)) + (Real.rpow B (1 / 8 : ℝ))) - (Real.rpow C (1 / 8 : ℝ))) := by
  have hratio : (7 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    change ((7 : ℕ) : ℝ) * RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b at hdegree
    simpa only [Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ (7 : ℕ) := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hdeg : RNotes.PartI.Chapter17.Degree 7 a b :=
    ⟨ha0, ha1, hb0, hb1, hnome⟩
  have h := RNotes.PartI.Chapter17.Entry_17_3_14.entry_17_3_14 a b hdeg
  change Real.sqrt ((1 + Real.sqrt (a * b) +
      Real.sqrt ((1 - a) * (1 - b))) / 2) =
      Real.rpow (a * b) (1 / 8 : ℝ) +
        Real.rpow ((1 - a) * (1 - b)) (1 / 8 : ℝ) -
        Real.rpow (a * b * (1 - a) * (1 - b)) (1 / 8 : ℝ) at h
  rw [show a * b * (1 - a) * (1 - b) =
      (a * b) * ((1 - a) * (1 - b)) by ring] at h
  exact h
