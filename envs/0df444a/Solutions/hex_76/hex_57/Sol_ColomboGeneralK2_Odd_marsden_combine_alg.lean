-- Prove2me | solution 1 for ColomboGeneralK2.Odd.marsden_combine_alg
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:47:45.255005+00:00
-- url     : https://prove2.me/submissions/84a0a3b8-1a88-4e66-a041-59f762bf5373

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution (T0 T1 Tm t y M : ℝ) :
    (t - T1) * ((t - Tm) * M) * (y - T0) +
        (t - Tm) * ((t - T0) * M) * (T1 - y) =
      (t - y) * ((t - Tm) * M) * (T1 - T0) := by
  ring
