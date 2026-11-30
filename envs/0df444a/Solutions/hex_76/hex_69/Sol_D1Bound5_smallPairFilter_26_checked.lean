-- Prove2me | solution 1 for D1Bound5.smallPairFilter_26_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:19:37.963817+00:00
-- url     : https://prove2.me/submissions/a283bd21-696f-45b9-8958-a4769b2230a6

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_31.hex_0e.Def_D1Bound5_SmallPairGraphCheck_Definitions
import Definitions.hex_1c.hex_e2.Def_D1Bound5_SmallPairGraphInputs26_Definitions_001
import Definitions.hex_d9.hex_5b.Def_D1Bound5_SmallPairGraphInputs26_Definitions_002
import Definitions.hex_bc.hex_d3.Def_D1Bound5_SmallPairGraphInputs26_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    largePairVertices smallPairA_26 smallPairB_26 smallPairClosure_26 = smallPairLarge_26 := by
  decide +kernel



end D1Bound5
end
