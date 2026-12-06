-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_5_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:49:24.207008+00:00
-- url     : https://prove2.me/submissions/cc5b1dfa-7504-4b32-9f1a-d5498a7fbf57

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_ae.hex_98.Def_RNotes_PartI_Chapter17_Entry_17_3_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_5_a`

Title: Degree-4 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.5, p. 385.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_5.entry_17_3_5` (module `RNotes.PartI.Chapter17.Entry_17_3_5`), which proves statement `RNotes.PartI.Chapter17.e17305` of `RNotes.PartI.Chapter17.Statements` for all real parameters. This node is the first conjunct of e17305: (1/2) * m = (1 + b^(1/4)) / (1 + (1-a)^(1/4)).
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: rnote takes the multiplier as a variable m with hypothesis Multiplier a b m (m = K a / K b); the node defines m := ch17K a / ch17K b, so instantiate m with that value.
Difference: rnote writes (1/2) * m, the node m / 2; rp vs Real.rpow (definitional alias).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 4 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (m / 2) = ((1 + (Real.rpow b (1 / 4 : ℝ))) / (1 + (Real.rpow (1 - a) (1 / 4 : ℝ)))) := by
  have hratio : (4 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    simpa only [ch17Degree, ch17K, RNotes.PartI.Chapter17.K,
      Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ 4 := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hdeg : RNotes.PartI.Chapter17.Degree 4 a b :=
    ⟨ha0, ha1, hb0, hb1, hnome⟩
  have hmult : RNotes.PartI.Chapter17.Multiplier a b
      (RNotes.PartI.Chapter17.K a / RNotes.PartI.Chapter17.K b) := rfl
  have hentry := RNotes.PartI.Chapter17.Entry_17_3_5.entry_17_3_5
    a b (RNotes.PartI.Chapter17.K a / RNotes.PartI.Chapter17.K b)
  unfold RNotes.PartI.Chapter17.e17305 at hentry
  have hfirst := (hentry ⟨hdeg, hmult⟩).1
  have hK (x : ℝ) : ch17K x = RNotes.PartI.Chapter17.K x := by
    simp only [ch17K, RNotes.PartI.Chapter17.K]
  change (ch17K a / ch17K b) / 2 = _
  rw [hK a, hK b]
  calc
    (RNotes.PartI.Chapter17.K a / RNotes.PartI.Chapter17.K b) / 2 =
        (1 / 2 : ℝ) * (RNotes.PartI.Chapter17.K a /
          RNotes.PartI.Chapter17.K b) := by ring
    _ = _ := by simpa only [RNotes.PartI.Chapter17.rp] using hfirst
