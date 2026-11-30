-- Prove2me | solution 1 for QEC.Coding.BDL26LogicalDefectStorage.decoded_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T10:54:18.731554+00:00
-- url     : https://prove2.me/submissions/3992eb49-ad94-4cbb-a050-cf2fadca7a90

import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
import Definitions.hex_2a.hex_0f.Def_QEC_Semantics_Dynamics_ProtectedObservableDecay
import Definitions.hex_dd.hex_f1.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectStorage
import Theorems.hex_e5.hex_dc.Thm_QEC_Coding_BDL26LogicalDefectStorage_encoded_bound
import Theorems.hex_52.hex_08.Thm_QEC_Coding_BDL26LogicalDefectStorage_decoded_le_encoded
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalDefectStorage
open Classical Semantics BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26PairedDecoderChannel
open scoped BigOperators TensorProduct
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26LogicalDefectStorage._p2m_local_instance_444300d501_96
attribute [local instance] QEC.Coding.BDL26LogicalDefectStorage._p2m_local_instance_444300d501_97
namespace QEC.Coding.BDL26LogicalDefectStorage
theorem _root_.solution (rate : Rate S n) (beta : ℝ)
    (hn : ∀ qa omega, 0 ≤ rate qa omega)
    (hDB : ∀ qa omega, rate qa (BDL26BoundedRateDavies.oppositeFrequency S (n+2) omega) =
      Real.exp (-beta * omega.val) * rate qa omega)
    (eta : DensityOperator Qubit.QubitSpace) (t : ℝ) (ht : 0 ≤ t) :
    decodedError S n rate beta eta t ht ≤ 8 * t * g S n rate * mass S n beta :=
  (decoded_le_encoded S n rate beta eta t ht).trans (encoded_bound S n rate beta hn hDB eta t ht)
end QEC.Coding.BDL26LogicalDefectStorage
