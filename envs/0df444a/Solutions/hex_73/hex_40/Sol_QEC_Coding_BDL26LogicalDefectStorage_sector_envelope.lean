-- Prove2me | solution 1 for QEC.Coding.BDL26LogicalDefectStorage.sector_envelope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T10:41:28.924739+00:00
-- url     : https://prove2.me/submissions/d1d3b24a-feea-4b4e-99ba-fc41aac70756

import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
import Definitions.hex_2a.hex_0f.Def_QEC_Semantics_Dynamics_ProtectedObservableDecay
import Definitions.hex_dd.hex_f1.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectStorage
import Theorems.hex_76.hex_67.Thm_QEC_Coding_BDL26LogicalDefectStorage_mass_union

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
theorem _root_.solution (beta q : ℝ) (_hq : 0 ≤ q)
    (hx : xMass S n beta ≤ 2*q) (hz : zMass S n beta ≤ 2*q) : mass S n beta ≤ 4*q := by
  have h := mass_union S n beta
  linarith
end QEC.Coding.BDL26LogicalDefectStorage
