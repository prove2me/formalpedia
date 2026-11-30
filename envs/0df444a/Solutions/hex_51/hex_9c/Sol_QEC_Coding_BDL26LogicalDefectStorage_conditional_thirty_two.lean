-- Prove2me | solution 1 for QEC.Coding.BDL26LogicalDefectStorage.conditional_thirty_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T03:11:21.082049+00:00
-- url     : https://prove2.me/submissions/f9eb7196-9e1e-4758-b34a-d61581ffc703

import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
import Definitions.hex_2a.hex_0f.Def_QEC_Semantics_Dynamics_ProtectedObservableDecay
import Definitions.hex_dd.hex_f1.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectStorage
import Theorems.hex_8e.hex_f3.Thm_QEC_Coding_BDL26LogicalDefectStorage_g_nonneg
import Theorems.hex_17.hex_c2.Thm_QEC_Coding_BDL26LogicalDefectStorage_storage_eight
import Theorems.hex_73.hex_40.Thm_QEC_Coding_BDL26LogicalDefectStorage_sector_envelope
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
theorem _root_.solution (rate : Rate S n) (beta q : ℝ) (hq : 0 ≤ q)
    (hn : ∀ qa omega, 0 ≤ rate qa omega)
    (hDB : ∀ qa omega, rate qa (BDL26BoundedRateDavies.oppositeFrequency S (n+2) omega) =
      Real.exp (-beta * omega.val) * rate qa omega)
    (hx : xMass S n beta ≤ 2*q) (hz : zMass S n beta ≤ 2*q)
    (eta : DensityOperator Qubit.QubitSpace) (t : ℝ) (ht : 0 ≤ t) :
    encodedError S n rate beta eta t ht ≤ 32 * t * g S n rate * q ∧
    decodedError S n rate beta eta t ht ≤ 32 * t * g S n rate * q := by
  obtain ⟨he,hd⟩ := storage_eight S n rate beta hn hDB eta t ht
  have hg := g_nonneg S n rate
  have hc : 8 * t * g S n rate * mass S n beta ≤ 32 * t * g S n rate * q := by
    calc
      _ ≤ 8 * t * g S n rate * (4*q) :=
        mul_le_mul_of_nonneg_left (sector_envelope S n beta q hq hx hz) (by positivity)
      _ = _ := by ring
  exact ⟨he.trans hc,hd.trans hc⟩
end QEC.Coding.BDL26LogicalDefectStorage
