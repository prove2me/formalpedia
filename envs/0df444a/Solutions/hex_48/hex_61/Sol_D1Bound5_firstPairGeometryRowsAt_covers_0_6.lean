-- Prove2me | solution 1 for D1Bound5.firstPairGeometryRowsAt_covers_0_6
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:38:34.546665+00:00
-- url     : https://prove2.me/submissions/f323623b-f3c6-47e8-8cd3-a5c9c2184283

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_b2.hex_1a.Def_D1Bound5_FirstPairData_Definitions
import Definitions.hex_c1.hex_8f.Def_D1Bound5_FirstPairGeometryData_Definitions_002

section
namespace D1Bound5
open QuadInt



namespace FirstPairGeometryRow






























end FirstPairGeometryRow

set_option maxHeartbeats 0
set_option maxRecDepth 100000

















































































































































































theorem _root_.solution :
    firstPairRepresentatives_0_6 ⊆ (firstPairGeometryRowsAt 0 6).toFinset := by
  decide +kernel













end D1Bound5
end
