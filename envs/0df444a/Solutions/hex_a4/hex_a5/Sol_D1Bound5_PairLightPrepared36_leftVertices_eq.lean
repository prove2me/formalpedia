-- Prove2me | solution 1 for D1Bound5.PairLightPrepared36.leftVertices_eq
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:21:20.12495+00:00
-- url     : https://prove2.me/submissions/80d812cc-952a-41ae-a11c-785ea68b2214

import Init
import Mathlib.Algebra.Order.Ring.Abs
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
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9a.hex_15.Def_D1Bound5_PairBipartiteCheck_Definitions
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_aa.hex_a1.Def_D1Bound5_SmallPairGraphInputs36_Definitions_003
import Definitions.hex_21.hex_cd.Def_D1Bound5_SmallPairGraphInputs36_Definitions_004
import Definitions.hex_22.hex_f4.Def_D1Bound5_SmallPairLightData36LeftVertices_Definitions

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    leftVertices = (pairSplitByMask smallPairLarge_36 PairGraphPrepared36.colors).1.map pairLightCoordinates := by
  decide +kernel















end D1Bound5.PairLightPrepared36
end
