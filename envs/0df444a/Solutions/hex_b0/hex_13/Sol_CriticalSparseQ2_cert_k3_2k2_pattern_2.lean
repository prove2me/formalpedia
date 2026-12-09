-- Prove2me | solution 2 for CriticalSparseQ2.cert_k3_2k2_pattern
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:09:17.122215+00:00
-- url     : https://prove2.me/submissions/d8317526-d3e1-41a1-87d5-1c89326fffc9

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution :
    ∀ i j, i < 7 → j < 7 → i ≠ j →
      (if isEdge_k3_2k2 i j then scaledInv 3 504 U_k3_2k2 i j = 0
       else scaledInv 3 504 U_k3_2k2 i j ≠ 0) := by
  intro i j hi hj hne
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => exact False.elim (hne rfl)
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 => decide
  | _ + 7, _ => exact False.elim (by omega)
  | _, _ + 7 => exact False.elim (by omega)
