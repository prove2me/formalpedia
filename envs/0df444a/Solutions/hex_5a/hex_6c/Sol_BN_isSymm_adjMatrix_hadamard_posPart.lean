-- Prove2me | solution 1 for BN.isSymm_adjMatrix_hadamard_posPart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:51:03.871056+00:00
-- url     : https://prove2.me/submissions/39423b6f-b115-4e1b-b18f-72fe6fa01433

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Theorems.hex_1b.hex_49.Thm_BN_posPart_isSymm

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution {X : Matrix V V ℝ} (hX : X.IsSymm) :
    (G.adjMatrix ℝ ⊙ posPart X).IsSymm := by
  rw [IsSymm, transpose_hadamard, G.transpose_adjMatrix, posPart_isSymm hX]
end BN
