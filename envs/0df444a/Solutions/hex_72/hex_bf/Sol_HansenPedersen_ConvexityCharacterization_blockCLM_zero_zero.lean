-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:58:57.903876+00:00
-- url     : https://prove2.me/submissions/479222db-e2cf-443e-a709-c9e2a2953849

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply

set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
omit [CompleteSpace K]
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution (a d : L K) :
    blockCLM a 0 0 d = HansenPedersen.Internal.diagMapCLM a d := by
  ext x
  simp [HansenPedersen.Internal.diagMapCLM_apply]
end HansenPedersen.ConvexityCharacterization
