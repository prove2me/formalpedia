-- Prove2me | solution 1 for QEC.Coding.BDL26LogicalDefectProtection.projector_dressed_Z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T19:26:42.31608+00:00
-- url     : https://prove2.me/submissions/00617f93-9d70-4a08-91ac-395d509bd392

import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_17.hex_f8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundedRateDavies
import Definitions.hex_ae.hex_7a.Def_QEC_Coding_Core_Duality
import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Theorems.hex_ca.hex_f4.Thm_QEC_Coding_BDL26BareLogicalPair_logicalZ_normalizer
import Theorems.hex_5c.hex_c7.Thm_QEC_Coding_BDL26PairedDecoderPhase_atom_mul_phaseOperator
import Theorems.hex_cc.hex_04.Thm_QEC_Coding_BDL26PairedDecoderPhase_normalizer_commute_atom
import Theorems.hex_56.hex_c7.Thm_QEC_Coding_BDL26PairedDecoderPhase_phaseOperator_mul_atom
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

section
noncomputable section
namespace QEC.Coding.BDL26LogicalDefectProtection
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
private theorem normalizer_selected (A : Finset (Visible S n)) (L : Binary (Physical S (n+2)))
    (hL : (code S n).InBinaryNormalizer L) :
    Commute (dressed S n L) (BDL26TwoSectorBadProjector.selected S (n+2) A) := by
  change Commute (dressed S n L) (∑ s ∈ A, atom S n s)
  apply Commute.sum_right
  intro s _
  have hc := normalizer_commute_atom S n L hL s
  have hp : Commute (phaseOperator S n L) (atom S n s) :=
    (phaseOperator_mul_atom S n L s).trans (atom_mul_phaseOperator S n L s).symm
  exact hc.mul_left hp
end QEC.Coding.BDL26LogicalDefectProtection
end
end

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalDefectProtection
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26LogicalDefectProtection._p2m_local_instance_6c2d909602_23
attribute [local instance] QEC.Coding.BDL26LogicalDefectProtection._p2m_local_instance_6c2d909602_24
namespace QEC.Coding.BDL26LogicalDefectProtection
theorem _root_.solution : Commute (BDL26PairedDecoderChannel.dressedZ S n) (protectedProjector S n) :=
  normalizer_selected S n _ _ (BDL26BareLogicalPair.logicalZ_normalizer S (n+2))
end QEC.Coding.BDL26LogicalDefectProtection
