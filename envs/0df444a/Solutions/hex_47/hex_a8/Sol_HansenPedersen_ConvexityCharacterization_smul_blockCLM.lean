-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.smul_blockCLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:23.728579+00:00
-- url     : https://prove2.me/submissions/bf515461-b243-4bf6-92c7-c0b2fab38bf3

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
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution (t : ℝ) (a b c d : L K) :
    t • blockCLM a b c d = blockCLM (t • a) (t • b) (t • c) (t • d) := by
  ext x
  apply WithLp.ofLp_injective
  ext
  · change t • (a x.fst + b x.snd) = t • a x.fst + t • b x.snd
    simp
  · change t • (c x.fst + d x.snd) = t • c x.fst + t • d x.snd
    simp
end HansenPedersen.ConvexityCharacterization
