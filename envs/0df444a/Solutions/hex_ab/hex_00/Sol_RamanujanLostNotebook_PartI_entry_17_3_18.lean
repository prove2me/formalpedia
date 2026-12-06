-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_18
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:23:14.53595+00:00
-- url     : https://prove2.me/submissions/838e7c69-9e0b-4669-bbd4-0b626e04552e

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_79.hex_f7.Def_RNotes_PartI_Chapter17_Entry_17_3_18
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_18`

Title: Degree-31 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.18, p. 390.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_18.entry_17_3_18` (module `RNotes.PartI.Chapter17.Entry_17_3_18`), which proves statement `RNotes.PartI.Chapter17.e17318` of `RNotes.PartI.Chapter17.Statements` for all real parameters.
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: notation. rnote's A a b, B a b, C a b are the eighth roots rp (a*b) (1/8), rp ((1-a)*(1-b)) (1/8), rp (a*b*(1-a)*(1-b)) (1/8), and S a b is the node's S; the node's let-bound A, B, C are the radicands a*b, (1-a)*(1-b), A*B, so the radicand of C differs from rnote's only by reassociation.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 31 a b) :
    let A : ℝ := a * b;
    let B : ℝ := (1 - a) * (1 - b);
    let C : ℝ := A * B;
    let S : ℝ := Real.sqrt ((1 + Real.sqrt A + Real.sqrt B) / 2);
    S = (((((1 + (Real.rpow A (1 / 4 : ℝ))) + (Real.rpow B (1 / 4 : ℝ))) - (Real.rpow A (1 / 8 : ℝ))) - (Real.rpow B (1 / 8 : ℝ))) - (Real.rpow C (1 / 8 : ℝ))) := by
  have hratio : (31 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    change ((31 : ℕ) : ℝ) * RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b at hdegree
    simpa only [Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ (31 : ℕ) := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hdeg : RNotes.PartI.Chapter17.Degree 31 a b :=
    ⟨ha0, ha1, hb0, hb1, hnome⟩
  have h := RNotes.PartI.Chapter17.Entry_17_3_18.entry_17_3_18 a b hdeg
  change Real.sqrt ((1 + Real.sqrt (a * b) +
      Real.sqrt ((1 - a) * (1 - b))) / 2) =
      1 + Real.rpow (a * b) (1 / 4 : ℝ) +
        Real.rpow ((1 - a) * (1 - b)) (1 / 4 : ℝ) -
        Real.rpow (a * b) (1 / 8 : ℝ) -
        Real.rpow ((1 - a) * (1 - b)) (1 / 8 : ℝ) -
        Real.rpow (a * b * (1 - a) * (1 - b)) (1 / 8 : ℝ) at h
  rw [show a * b * (1 - a) * (1 - b) =
      (a * b) * ((1 - a) * (1 - b)) by ring] at h
  exact h
