-- Prove2me | solution 2 for HeisenbergDavenport.areaSum_contract_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:07:41.250207+00:00
-- url     : https://prove2.me/submissions/d2d70aa2-514c-4745-abe4-d108331fdb45

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9
import Theorems.hex_ab.hex_db.Thm_HeisenbergDavenport_areaSum_append

open HeisenbergDavenport

theorem solution (pre post : List HElem) (u w : HElem) :
    areaSum (pre ++ [u, w] ++ post) =
        areaSum (pre ++ [⟨u.x + w.x, u.y + w.y, 0⟩] ++ post) + det2 u w ∧
    areaSum (pre ++ [w, u] ++ post) =
        areaSum (pre ++ [⟨u.x + w.x, u.y + w.y, 0⟩] ++ post) - det2 u w := by
  let uw : HElem := ⟨u.x + w.x, u.y + w.y, 0⟩
  have hL : areaSum ([u, w] ++ post) = areaSum ([uw] ++ post) + det2 u w := by
    simp only [uw, List.cons_append, List.nil_append, areaSum, vecXSum, vecYSum, det2]
    simp only [Int.add_mul, Int.mul_add]
    omega
  have hR : areaSum ([w, u] ++ post) = areaSum ([uw] ++ post) - det2 u w := by
    simp only [uw, List.cons_append, List.nil_append, areaSum, vecXSum, vecYSum, det2]
    simp only [Int.add_mul, Int.mul_add]
    rw [Int.mul_comm w.x u.y, Int.mul_comm w.y u.x]
    omega
  have hx1 : vecXSum ([u, w] ++ post) = vecXSum ([uw] ++ post) := by
    simp [uw, vecXSum, Int.add_assoc]
  have hy1 : vecYSum ([u, w] ++ post) = vecYSum ([uw] ++ post) := by
    simp [uw, vecYSum, Int.add_assoc]
  have hx2 : vecXSum ([w, u] ++ post) = vecXSum ([uw] ++ post) := by
    simp [uw, vecXSum]; omega
  have hy2 : vecYSum ([w, u] ++ post) = vecYSum ([uw] ++ post) := by
    simp [uw, vecYSum]; omega
  constructor
  · change areaSum (pre ++ [u, w] ++ post) = areaSum (pre ++ [uw] ++ post) + det2 u w
    rw [List.append_assoc pre [u, w] post, areaSum_append pre ([u, w] ++ post)]
    rw [List.append_assoc pre [uw] post, areaSum_append pre ([uw] ++ post)]
    rw [hL, hx1, hy1]
    omega
  · change areaSum (pre ++ [w, u] ++ post) = areaSum (pre ++ [uw] ++ post) - det2 u w
    rw [List.append_assoc pre [w, u] post, areaSum_append pre ([w, u] ++ post)]
    rw [List.append_assoc pre [uw] post, areaSum_append pre ([uw] ++ post)]
    rw [hR, hx2, hy2]
    omega
