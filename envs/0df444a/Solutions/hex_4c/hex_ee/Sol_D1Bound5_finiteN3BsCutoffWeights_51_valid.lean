-- Prove2me | solution 1 for D1Bound5.finiteN3BsCutoffWeights_51_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:44:33.122706+00:00
-- url     : https://prove2.me/submissions/6fb6c4c5-3207-4e6b-bcf6-9b109097bbe1

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_8a.hex_db.Def_D1Bound5_FiniteN3FixedHeight_Definitions
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002
import Definitions.hex_1b.hex_74.Def_D1Bound5_OneSmallN3BsFixedArithmetic_Definitions
import Definitions.hex_01.hex_93.Def_D1Bound5_OneSmallRows_Definitions

section
namespace D1Bound5
open QuadInt

/- Exact evaluated N3 coefficient certificates on the bs anchors. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0















































































































































































































theorem _root_.solution :
    FiniteN3FixedBound oneSmallCutoffRow_51.triple.anchorB
      oneSmallCutoffRow_51.triple.anchorS oneSmallCutoffRow_51.Mbs
      finiteN3BsCutoffWeights_51 := by
  decide +kernel























end D1Bound5
end
