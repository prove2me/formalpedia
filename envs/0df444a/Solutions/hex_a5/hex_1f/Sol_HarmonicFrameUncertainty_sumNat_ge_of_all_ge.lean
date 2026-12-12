-- Prove2me | solution 1 for HarmonicFrameUncertainty.sumNat_ge_of_all_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:44:20.612645+00:00
-- url     : https://prove2.me/submissions/f952cf69-6251-422d-9eee-90718f1191b7

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (m : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, m ≤ x) → xs.length * m ≤ sumNat xs
  | [], _ => by simp [sumNat]
  | a :: tl, hall => by
    have ha : m ≤ a := hall a (List.Mem.head tl)
    have htl := solution m tl (fun x hx => hall x (List.Mem.tail a hx))
    simp only [List.length_cons, sumNat, Nat.add_mul, Nat.one_mul]
    omega
