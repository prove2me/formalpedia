-- Prove2me | solution 1 for QEC.Coding.BDL26LogicalDefectStorage.mass_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T10:29:10.617564+00:00
-- url     : https://prove2.me/submissions/9ec0c523-17f2-439d-a819-a5afb2b9605e

import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
import Definitions.hex_2a.hex_0f.Def_QEC_Semantics_Dynamics_ProtectedObservableDecay
import Definitions.hex_dd.hex_f1.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectStorage
import Theorems.hex_47.hex_58.Thm_QEC_Coding_BDL26LogicalDefectProtection_tail_exact
import Theorems.hex_eb.hex_77.Thm_QEC_Coding_BDL26TwoSectorBadProjector_tail_exact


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
theorem _root_.solution (beta : ℝ) :
    mass S n beta = xMass S n beta + zMass S n beta - xMass S n beta * zMass S n beta :=
  BDL26LogicalDefectProtection.tail_exact S n beta
end QEC.Coding.BDL26LogicalDefectStorage
