-- Prove2me | solution 2 for ColomboGeneralK2.Odd.marsden_combine_alg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:05.11313+00:00
-- url     : https://prove2.me/submissions/f6573dd8-6c94-44c9-a5c0-f0a325f744df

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
namespace ColomboGeneralK2.Odd
theorem _root_.solution (T0 T1 Tm t y M : ℝ) :
    (t - T1) * ((t - Tm) * M) * (y - T0) +
        (t - Tm) * ((t - T0) * M) * (T1 - y) =
      (t - y) * ((t - Tm) * M) * (T1 - T0) := by
  ring
end ColomboGeneralK2.Odd
