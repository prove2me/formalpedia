-- Prove2me | solution 1 for D1Bound5.smallPairFilter_43_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:38:08.977858+00:00
-- url     : https://prove2.me/submissions/79eef365-96ec-4440-aa17-d588d91168e0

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
import Definitions.hex_cc.hex_8c.Def_D1Bound5_SmallPairGraphInputs43_Definitions_001
import Definitions.hex_5a.hex_3b.Def_D1Bound5_SmallPairGraphInputs43_Definitions_002
import Definitions.hex_02.hex_40.Def_D1Bound5_SmallPairGraphInputs43_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    largePairVertices smallPairA_43 smallPairB_43 smallPairClosure_43 = smallPairLarge_43 := by
  decide +kernel



end D1Bound5
end
