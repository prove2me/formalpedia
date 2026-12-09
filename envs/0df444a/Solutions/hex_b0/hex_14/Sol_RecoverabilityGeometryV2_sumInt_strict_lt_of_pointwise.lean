-- Prove2me | solution 1 for RecoverabilityGeometryV2.sumInt_strict_lt_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:51:00.797604+00:00
-- url     : https://prove2.me/submissions/99b09f22-7637-496c-b0be-d5c300b8053d

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution :
    ∀ (xs ys : List Int) (hlen : xs.length = ys.length), xs ≠ [] ->
      (∀ i (h : i < xs.length), xs[i] < ys[i]'(hlen ▸ h)) ->
      sumInt xs < sumInt ys
  | [], [], _, hne, _ => absurd rfl hne
  | [x], [y], _, _, hpt => by
      have h0 := hpt 0 (by simp)
      simp [sumInt]
      exact h0
  | x :: x2 :: xs, y :: y2 :: ys, hlen, _, hpt => by
      have h0 : x < y := hpt 0 (by simp)
      have hlen' : (x2 :: xs).length = (y2 :: ys).length := by
        simp only [List.length_cons] at hlen ⊢
        omega
      have htail : sumInt (x2 :: xs) < sumInt (y2 :: ys) :=
        solution (x2 :: xs) (y2 :: ys) hlen' (by simp)
          (fun i hi => by
            have hi' : i + 1 < (x :: x2 :: xs).length := by simp at hi ⊢; omega
            simpa using hpt (i + 1) hi')
      simp only [sumInt] at htail ⊢
      omega
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
