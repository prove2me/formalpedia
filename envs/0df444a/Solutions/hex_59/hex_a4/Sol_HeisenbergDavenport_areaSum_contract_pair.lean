-- Prove2me | solution 1 for HeisenbergDavenport.areaSum_contract_pair
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:05:20.184998+00:00
-- url     : https://prove2.me/submissions/727d8c70-4934-4f1e-80a2-3f8df34fed61

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (pre post : List HElem) (u w : HElem) :
    areaSum (pre ++ [u, w] ++ post) =
        areaSum (pre ++ [⟨u.x + w.x, u.y + w.y, 0⟩] ++ post) + det2 u w ∧
    areaSum (pre ++ [w, u] ++ post) =
        areaSum (pre ++ [⟨u.x + w.x, u.y + w.y, 0⟩] ++ post) - det2 u w := by
  have hx : ∀ l1 l2 : List HElem, vecXSum (l1 ++ l2) = vecXSum l1 + vecXSum l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [vecXSum]
    | cons g gs ih => simp only [List.cons_append, vecXSum, ih]; omega
  have hy : ∀ l1 l2 : List HElem, vecYSum (l1 ++ l2) = vecYSum l1 + vecYSum l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [vecYSum]
    | cons g gs ih => simp only [List.cons_append, vecYSum, ih]; omega
  have ha : ∀ l1 l2 : List HElem, areaSum (l1 ++ l2) =
      areaSum l1 + areaSum l2 + (vecXSum l1 * vecYSum l2 - vecYSum l1 * vecXSum l2) := by
    intro l1 l2
    induction l1 with
    | nil => simp [areaSum, vecXSum, vecYSum]
    | cons g gs ih =>
      simp only [List.cons_append, areaSum, ih, hx, hy, vecXSum, vecYSum]
      grind
  simp only [List.append_assoc, ha, hx, hy, List.cons_append, List.nil_append, areaSum, vecXSum, vecYSum, det2]
  constructor <;> grind
