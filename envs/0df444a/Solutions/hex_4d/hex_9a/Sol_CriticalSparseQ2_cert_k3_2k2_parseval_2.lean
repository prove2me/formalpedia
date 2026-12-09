-- Prove2me | solution 2 for CriticalSparseQ2.cert_k3_2k2_parseval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:08:43.699362+00:00
-- url     : https://prove2.me/submissions/58cb6cf3-1999-4166-b2e6-8f42b5f5e57b

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution :
    ∀ a b, a < 3 → b < 3 → colDot 7 U_k3_2k2 a b = 504 * delta a b := by
  intro a b ha hb
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide
  | _ + 3, _ => exact False.elim (by omega)
  | _, _ + 3 => exact False.elim (by omega)
