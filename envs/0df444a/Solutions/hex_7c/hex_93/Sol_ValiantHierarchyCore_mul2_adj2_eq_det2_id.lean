-- Prove2me | solution 1 for ValiantHierarchyCore.mul2_adj2_eq_det2_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:53:00.196518+00:00
-- url     : https://prove2.me/submissions/18324c81-24ba-4828-966c-1f3b5b5a9a9b

import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J

open ValiantHierarchyCore

theorem solution (M : Mat2) :
    mul2 M (adj2 M) = ⟨det2 M, 0, 0, det2 M⟩ := by
  unfold mul2 adj2 det2
  have h1 : M.a * M.d + M.b * -M.c = M.a * M.d - M.b * M.c := by rw [Int.mul_neg]; omega
  have h2 : M.a * -M.b + M.b * M.a = 0 := by rw [Int.mul_neg, Int.mul_comm M.b M.a]; omega
  have h3 : M.c * M.d + M.d * -M.c = 0 := by rw [Int.mul_neg, Int.mul_comm M.d M.c]; omega
  have h4 : M.c * -M.b + M.d * M.a = M.a * M.d - M.b * M.c := by
    rw [Int.mul_neg, Int.mul_comm M.c M.b, Int.mul_comm M.d M.a]; omega
  rw [h1, h2, h3, h4]
