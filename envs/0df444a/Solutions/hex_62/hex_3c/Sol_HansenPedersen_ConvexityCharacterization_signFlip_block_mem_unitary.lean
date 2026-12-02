-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.signFlip_block_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:01.882126+00:00
-- url     : https://prove2.me/submissions/dcf40a09-1437-4844-bcc2-a46768577a73

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_be.hex_fd.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_mul
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_dd.hex_a6.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_star
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero



set_option autoImplicit true
open HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
open scoped ComplexOrder
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)] :
    blockCLM (1 : L K) 0 0 (- (1 : L K)) ∈ unitary (L (WithLp 2 (K × K))) := by
  rw [Unitary.mem_iff]
  constructor
  · rw [blockCLM_star, blockCLM_mul]
    ext x
    apply WithLp.ofLp_injective
    ext
    · simp
    · simp
  · rw [blockCLM_star, blockCLM_mul]
    ext x
    apply WithLp.ofLp_injective
    ext
    · simp
    · simp
end HansenPedersen.ConvexityCharacterization
