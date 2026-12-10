-- Prove2me | solution 1 for YM227.two_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:23:51.363909+00:00
-- url     : https://prove2.me/submissions/a95476fd-0bef-4c84-9050-4c2d53a9026c

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_9c.hex_ed.Thm_YM227_one_mul_z
import Theorems.hex_01.hex_83.Thm_YM227_succ_mul_z

open YM227

theorem solution (x : Nat) : 2 * x = x + x :=
  Eq.trans (succ_mul_z 1 x) (congrArg (· + x) (one_mul_z x))
