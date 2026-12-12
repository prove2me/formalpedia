-- Prove2me | solution 1 for ExtremalPolynomialGeometry.entrywise_monotone_rayleigh_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:40:18.521913+00:00
-- url     : https://prove2.me/submissions/64d03d3d-b81b-4045-b269-39a058aa0445

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution
    (pairs : List (Int × Int × Int)) (hne : pairs ≠ [])
    (hpairs : ∀ t ∈ pairs, 0 < t.1 ∧ t.2.1 < t.2.2) :
    pairs.foldr (fun t acc => t.1 * t.2.1 + acc) 0
      < pairs.foldr (fun t acc => t.1 * t.2.2 + acc) 0 := by
  induction pairs with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    have hhd := hpairs hd (List.mem_cons_self ..)
    have hhd_lt : hd.1 * hd.2.1 < hd.1 * hd.2.2 := by
      have hpos : 0 < hd.1 * (hd.2.2 - hd.2.1) := Int.mul_pos hhd.1 (by omega)
      have hrew : hd.1 * (hd.2.2 - hd.2.1) = hd.1 * hd.2.2 - hd.1 * hd.2.1 := by grind
      omega
    cases tl with
    | nil => simp; exact hhd_lt
    | cons hd2 tl2 =>
      have htl := ih (by simp) (fun t ht => hpairs t (List.mem_cons_of_mem hd ht))
      omega
