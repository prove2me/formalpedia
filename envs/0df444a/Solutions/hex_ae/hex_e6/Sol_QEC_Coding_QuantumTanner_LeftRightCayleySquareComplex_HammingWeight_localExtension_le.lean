-- Prove2me | solution 1 for QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.HammingWeight_localExtension_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T00:43:27.476202+00:00
-- url     : https://prove2.me/submissions/fb2942f5-7fc7-447c-945a-ef6003069e97

import Definitions.hex_fa.hex_bd.Def_QEC_Coding_QuantumTanner_Core
import Definitions.hex_1f.hex_a2.Def_QEC_Coding_QuantumTanner_CayleyLink
import Definitions.hex_6f.hex_e8.Def_QEC_Coding_QLDPC_AsymptoticallyGoodFamily
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_81.hex_c3.Def_QEC_Coding_CSS_Distance
import Definitions.hex_dd.hex_7d.Def_QEC_Locality_CorrectableRegions_TwoCorrectableRegionsDimension
import Definitions.hex_13.hex_f9.Def_QEC_Semantics_ErrorCorrection_FiniteMeasurementDistance
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Definitions.hex_b5.hex_21.Def_QEC_Coding_QuantumTanner_Goodness
import Theorems.hex_3a.hex_36.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_incidentSquares_card
import Theorems.hex_4e.hex_ba.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_localExtension_support_subset


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.QuantumTanner
open Classical
open scoped TensorProduct
universe u v
open QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex
namespace QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex
theorem _root_.solution
    {G A B Square : Type v} [Group G] [Fintype G] [Fintype A] [Fintype B]
    [Fintype Square]
    (X : LeftRightCayleySquareComplex G A B Square)
    (vertex : G × Bool) (x : Word (ZMod 2) (A × B)) :
    HammingWeight (X.localExtension vertex x) ≤
      Fintype.card A * Fintype.card B := by
  rw [HammingWeight_eq_card_hammingSupport]
  exact (Finset.card_le_card (X.localExtension_support_subset vertex x)).trans_eq
    (X.incidentSquares_card vertex)
end QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex
