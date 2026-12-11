-- Prove2me | solution 1 for BarbaEhlichWojtas.mkEnv_ge4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:51:50.502816+00:00
-- url     : https://prove2.me/submissions/4a9afded-2efa-4ea3-843c-f491f784e55e

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (x0 x1 x2 x3 : Int) (i : Nat) (hi : i ≥ 4) : mkEnv x0 x1 x2 x3 i = mkEnv x0 x1 x2 x3 3 := by
  match i with
  | 0 | 1 | 2 | 3 => omega
  | k + 4 => rfl
