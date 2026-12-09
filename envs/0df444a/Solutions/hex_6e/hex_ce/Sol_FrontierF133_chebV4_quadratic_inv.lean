-- Prove2me | solution 1 for FrontierF133.chebV4_quadratic_inv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:28:46.879438+00:00
-- url     : https://prove2.me/submissions/dc541422-c4e3-4382-95ab-16659bf4fd96

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ
import Theorems.hex_78.hex_ba.Thm_FrontierF133_quad4_step

open FrontierF133

theorem solution (k : Nat) :
    chebV4 (k + 1) * chebV4 (k + 1) - 4 * chebV4 (k + 1) * chebV4 k + chebV4 k * chebV4 k = -2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec : chebV4 (k + 2) = 4 * chebV4 (k + 1) - chebV4 k := rfl
    rw [hrec, quad4_step (chebV4 k) (chebV4 (k + 1))]
    exact ih
