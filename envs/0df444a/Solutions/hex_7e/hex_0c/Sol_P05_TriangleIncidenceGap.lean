-- Prove2me | solution 1 for P05_TriangleIncidenceGap
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T04:04:47.683661+00:00
-- url     : https://prove2.me/submissions/eae73f2f-2549-4232-a4b3-3191aaa5de01

import Definitions.hex_3a.hex_1e.Def_P05_TriangleIncidenceGapModel

namespace P05TriangleIncidence

theorem degree_sum_min (ds : List Nat)
    (h : ∀ d ∈ ds, 4 ≤ d) : 4 * ds.length ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : 4 ≤ d := h d (by simp)
    have hr : ∀ x ∈ ds, 4 ≤ x := fun x hx => h x (by simp [hx])
    have H := ih hr
    simp only [List.length_cons, List.sum_cons]
    omega

theorem gap_from_triangle_incidence (s r e : Nat) (ds : List Nat)
    (h_edges : e + 3 * r = 21) (h_incid : 2 * e ≤ 3 * (s - r))
    (h_count : r ≤ s) (h_sum : ds.sum = 2 * e)
    (h_deg : ∀ d ∈ ds, 4 ≤ d)
    (h_vertices : e ≠ 0 → 5 ≤ ds.length)
    (h_empty : e = 0 → s = r) :
    s = 7 ∨ 11 ≤ s := by
  by_cases hz : e = 0
  · left
    have H := h_empty hz
    omega
  · right
    have hs := degree_sum_min ds h_deg
    have hv := h_vertices hz
    omega

end P05TriangleIncidence

open P05TriangleIncidence

theorem solution : P05TriangleIncidence.Statement :=
  gap_from_triangle_incidence
