-- Prove2me | solution 2 for QEC.Coding.BDL26LogicalDefectStorage.g_eq_lindblad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:25.1868+00:00
-- url     : https://prove2.me/submissions/02e9d092-4c39-4d9f-bf9a-8216be7fb335

import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
import Definitions.hex_2a.hex_0f.Def_QEC_Semantics_Dynamics_ProtectedObservableDecay
import Definitions.hex_dd.hex_f1.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectStorage
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalDefectStorage
open Classical Semantics BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26PairedDecoderChannel
open scoped BigOperators TensorProduct
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26LogicalDefectStorage._p2m_local_instance_444300d501_96
attribute [local instance] QEC.Coding.BDL26LogicalDefectStorage._p2m_local_instance_444300d501_97
theorem solution (rate : Rate S n) : g S n rate = lindbladDissipatorNorm (jumps S n rate) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
