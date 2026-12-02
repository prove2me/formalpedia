-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.blockCLM_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:18.214476+00:00
-- url     : https://prove2.me/submissions/a37d0667-e9c6-4c5a-bbbe-8f6d261a8828

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one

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
theorem _root_.solution (a b c d e f g h : L K) :
    blockCLM a b c d * blockCLM e f g h =
      blockCLM (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext x
  simp [blockCLM_apply, add_left_comm, add_comm]
end HansenPedersen.ConvexityCharacterization
