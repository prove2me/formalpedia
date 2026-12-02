-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.blockCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:45.620499+00:00
-- url     : https://prove2.me/submissions/cc43bf6c-9cfb-40be-a06c-7d33614a1b1e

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
omit [CompleteSpace K]
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution (a b c d : L K) (x : WithLp 2 (K × K)) :
    blockCLM a b c d x =
      WithLp.toLp 2 (a x.fst + b x.snd, c x.fst + d x.snd) := by
  simp [blockCLM]
end HansenPedersen.ConvexityCharacterization
