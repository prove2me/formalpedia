-- Prove2me | solution 1 for JensenOperatorInequality.hsumProj_blockDiagonal_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:47:00.684298+00:00
-- url     : https://prove2.me/submissions/c5061be3-a9ea-42c1-af22-dfe39443917a

import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero

set_option autoImplicit true
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_46
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_47
omit [CompleteSpace ℋ] [Nontrivial ℋ]
namespace JensenOperatorInequality
theorem _root_.solution (A B : QuantumState.B ℋ) (z : HSum ℋ) :
    hsumProj ℋ 1 (blockDiagonal A B z) = B (hsumProj ℋ 1 z) := by
  simp [blockDiagonal]
end JensenOperatorInequality
