-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.star_mul_selfAdjoint_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:48.25548+00:00
-- url     : https://prove2.me/submissions/ec84f263-d1e1-4ed2-a3e7-cac729614979

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix

set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution {T C : L K}
    (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (star C * T * C) := by
  change star (star C * T * C) = star C * T * C
  simp [mul_assoc, hT.star_eq]
end HansenPedersen.ConvexityCharacterization
