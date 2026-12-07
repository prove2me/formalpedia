-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.S7.of_RLV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:24:32.675146+00:00
-- url     : https://prove2.me/submissions/6b1bd001-9c6f-4a01-b66b-1d8eceede01d

import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedEmbeddingToM
import Definitions.hex_34.hex_4f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_SignedIdentityColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology Metric Kronecker
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem solution {Q : Type} [Fintype Q] (A : Matrix (Fin n) (Fin n) ℂ) (x : REV n Q) :
    Matrix.of (RLV A x) = A * Matrix.of x := by 
  rfl
