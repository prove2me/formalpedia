-- Prove2me | solution 1 for TunnellChallenge.tunnellMap_residual_stable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T17:43:54.801811+00:00
-- url     : https://prove2.me/submissions/81f4436c-0cba-4db9-bfc2-cdc65b1ac548

import Definitions.hex_76.hex_13.Def_TunnellMap_BranchSpec
import Definitions.hex_9a.hex_fe.Def_TunnellMap_Solution
import Theorems.hex_fa.hex_f2.Thm_TunnellChallenge_sourceLift_bridge
import Theorems.hex_80.hex_b6.Thm_TunnellChallenge_targetLift_bridge
import Theorems.hex_de.hex_32.Thm_TunnellChallenge_preferredTarget_bridge
import Theorems.hex_eb.hex_1e.Thm_TunnellChallenge_registeredResidualMatching_orbit_apply
import Theorems.hex_e3.hex_2d.Thm_TunnellChallenge_registeredResidualMatching_orbit_symm
import Theorems.hex_95.hex_0f.Thm_TunnellChallenge_registeredResidualMatching_target_rep
import Theorems.hex_24.hex_ac.Thm_TunnellChallenge_registeredResidualMatching_stable
import Theorems.hex_5c.hex_cc.Thm_TunnellChallenge_registeredResidualMatching_unique
import Theorems.hex_e9.hex_b9.Thm_TunnellChallenge_tunnellMap_residual_value
import Theorems.hex_47.hex_29.Thm_P2M_TunnellMap_orthogonalFrameExec_e__5f3ec14b19af
import Theorems.hex_ca.hex_34.Thm_P2M_TunnellMap_orthogonalFrameExec_e__63bfe0839bbf
import Theorems.hex_eb.hex_c3.Thm_P2M_TunnellMap_reduceFrame_e__0c16366f5bcb
import Theorems.hex_da.hex_99.Thm_P2M_TunnellMap_reduceFrame_e__3405bfd3c173
import Theorems.hex_b9.hex_1e.Thm_TunnellMap_BlockGen_remainingTrace_initial
import Theorems.hex_d1.hex_ff.Thm_TunnellMap_FreeInvolution_orbit_signAct
import Theorems.hex_17.hex_1e.Thm_TunnellMap_FreeInvolution_signAct_neg_one
import Theorems.hex_3a.hex_12.Thm_TunnellMap_FreeInvolution_signAct_one
import Theorems.hex_9c.hex_32.Thm_TunnellMap_FreeInvolution_signOf_canonicalRepresentative
import Theorems.hex_63.hex_06.Thm_TunnellMap_GloballyRanked_DAState_matchingOfTerminal_apply
import Theorems.hex_a1.hex_e6.Thm_TunnellMap_GloballyRanked_finalPartner_mem_proposalTargets
import Theorems.hex_fd.hex_e1.Thm_TunnellMap_GloballyRanked_insertEquiv_at_left
import Theorems.hex_21.hex_72.Thm_TunnellMap_GloballyRanked_insertEquiv_symm_at_right
import Theorems.hex_63.hex_99.Thm_TunnellMap_GloballyRanked_length_preferenceList
import Theorems.hex_2f.hex_25.Thm_TunnellMap_GloballyRanked_mem_preferenceList
import Theorems.hex_69.hex_3a.Thm_TunnellMap_OrderedGenerator_mem_orderedIndexList
import Theorems.hex_25.hex_63.Thm_TunnellMap_RecordDA_framesExec_apply
import Theorems.hex_77.hex_cc.Thm_TunnellMap_assemble_inl
import Theorems.hex_64.hex_e0.Thm_TunnellMap_assemble_inr
import Theorems.hex_42.hex_e9.Thm_TunnellMap_canonicalResidualMapOf_eq_signedPartner
import Theorems.hex_f0.hex_dd.Thm_TunnellMap_directionKey_negTriple
import Theorems.hex_9c.hex_34.Thm_TunnellMap_directionKey_primitiveDirection
import Theorems.hex_24.hex_df.Thm_TunnellMap_dot_tau
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
import Theorems.hex_3b.hex_f9.Thm_TunnellMap_isqrtK_eq
import Theorems.hex_ae.hex_ed.Thm_TunnellMap_keyLeExec_iff
import Theorems.hex_96.hex_73.Thm_TunnellMap_keyLtExec_iff
import Theorems.hex_83.hex_08.Thm_TunnellMap_minusVector_neg_source
import Theorems.hex_9c.hex_a1.Thm_TunnellMap_minusVector_neg_target
import Theorems.hex_21.hex_f7.Thm_TunnellMap_orbit_canonicalAResidualRepresentative
import Theorems.hex_08.hex_3e.Thm_TunnellMap_orbit_canonicalBResidualRepresentative
import Theorems.hex_8b.hex_14.Thm_TunnellMap_orbit_signActA
import Theorems.hex_71.hex_78.Thm_TunnellMap_orbit_signActB
import Theorems.hex_44.hex_a9.Thm_TunnellMap_orthogonalFrameExec_z
import Theorems.hex_8f.hex_a5.Thm_TunnellMap_plusVector_neg_source
import Theorems.hex_9b.hex_55.Thm_TunnellMap_plusVector_neg_target
import Theorems.hex_4c.hex_45.Thm_TunnellMap_polynomialTriple_neg
import Theorems.hex_02.hex_7b.Thm_TunnellMap_polynomialTriple_triplePolynomial
import Theorems.hex_0d.hex_ec.Thm_TunnellMap_primitiveDirection_idem
import Theorems.hex_83.hex_a4.Thm_TunnellMap_primitiveDirection_negTriple
import Theorems.hex_53.hex_c2.Thm_TunnellMap_primitiveDirection_two_vsmul
import Theorems.hex_a3.hex_3c.Thm_TunnellMap_primitivePartTriple_negTriple
import Theorems.hex_71.hex_81.Thm_TunnellMap_primitivePartTriple_two_vsmul
import Theorems.hex_10.hex_07.Thm_TunnellMap_qForm_aLift
import Theorems.hex_4a.hex_52.Thm_TunnellMap_qForm_bLift
import Theorems.hex_52.hex_0c.Thm_TunnellMap_qForm_tau
import Theorems.hex_5b.hex_f8.Thm_TunnellMap_qForm_vsmul
import Theorems.hex_d5.hex_74.Thm_TunnellMap_reduceFrame_z
import Theorems.hex_6e.hex_c0.Thm_TunnellMap_representativeEdgeKey_neg_source
import Theorems.hex_16.hex_5e.Thm_TunnellMap_representativeEdgeKey_neg_target
import Theorems.hex_1d.hex_7b.Thm_TunnellMap_residualSourceLift_neg
import Theorems.hex_bd.hex_d8.Thm_TunnellMap_residualTargetLift_neg
import Theorems.hex_0d.hex_23.Thm_TunnellMap_signActA_neg_one
import Theorems.hex_42.hex_4b.Thm_TunnellMap_signActA_one
import Theorems.hex_8e.hex_62.Thm_TunnellMap_signActB_neg_one
import Theorems.hex_16.hex_91.Thm_TunnellMap_signActB_one
import Theorems.hex_bc.hex_5e.Thm_TunnellMap_signedPartner_eq_preferredTarget
import Theorems.hex_e6.hex_6b.Thm_TunnellMap_tripleContent_negTriple
import Theorems.hex_84.hex_49.Thm_TunnellMap_tripleContent_orientDirection
import Theorems.hex_46.hex_de.Thm_TunnellMap_tripleContent_primitiveDirection
import Theorems.hex_c1.hex_be.Thm_TunnellMap_tripleContent_primitivePartTriple
import Theorems.hex_da.hex_e6.Thm_TunnellMap_tripleLexLtExec_iff
import Theorems.hex_e4.hex_ac.Thm_TunnellMap_triplePolynomial_coeff_one
import Theorems.hex_da.hex_cb.Thm_TunnellMap_triplePolynomial_coeff_two
import Theorems.hex_01.hex_72.Thm_TunnellMap_triplePolynomial_coeff_zero
import Theorems.hex_9e.hex_fa.Thm_TunnellMap_triplePolynomial_negTriple
import Theorems.hex_14.hex_4f.Thm_TunnellMap_triplePolynomial_vsmul
attribute [local simp] P2M_TunnellMap_orthogonalFrameExec_e__5f3ec14b19af
attribute [local simp] P2M_TunnellMap_orthogonalFrameExec_e__63bfe0839bbf
attribute [local simp] P2M_TunnellMap_reduceFrame_e__0c16366f5bcb
attribute [local simp] P2M_TunnellMap_reduceFrame_e__3405bfd3c173
attribute [local simp] TunnellMap.BlockGen.remainingTrace_initial
attribute [local simp] TunnellMap.FreeInvolution.orbit_signAct
attribute [local simp] TunnellMap.FreeInvolution.signAct_neg_one
attribute [local simp] TunnellMap.FreeInvolution.signAct_one
attribute [local simp] TunnellMap.FreeInvolution.signOf_canonicalRepresentative
attribute [local simp] TunnellMap.GloballyRanked.DAState.matchingOfTerminal_apply
attribute [local simp] TunnellMap.GloballyRanked.finalPartner_mem_proposalTargets
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_at_left
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_symm_at_right
attribute [local simp] TunnellMap.GloballyRanked.length_preferenceList
attribute [local simp] TunnellMap.GloballyRanked.mem_preferenceList
attribute [local simp] TunnellMap.OrderedGenerator.mem_orderedIndexList
attribute [local simp] TunnellMap.RecordDA.framesExec_apply
attribute [local simp] TunnellMap.assemble_inl
attribute [local simp] TunnellMap.assemble_inr
attribute [local simp] TunnellMap.directionKey_negTriple
attribute [local simp] TunnellMap.directionKey_primitiveDirection
attribute [local simp] TunnellMap.dot_tau
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply
attribute [local simp] TunnellMap.isqrtK_eq
attribute [local simp] TunnellMap.keyLeExec_iff
attribute [local simp] TunnellMap.keyLtExec_iff
attribute [local simp] TunnellMap.minusVector_neg_source
attribute [local simp] TunnellMap.minusVector_neg_target
attribute [local simp] TunnellMap.orbit_canonicalAResidualRepresentative
attribute [local simp] TunnellMap.orbit_canonicalBResidualRepresentative
attribute [local simp] TunnellMap.orbit_signActA
attribute [local simp] TunnellMap.orbit_signActB
attribute [local simp] TunnellMap.orthogonalFrameExec_z
attribute [local simp] TunnellMap.plusVector_neg_source
attribute [local simp] TunnellMap.plusVector_neg_target
attribute [local simp] TunnellMap.polynomialTriple_neg
attribute [local simp] TunnellMap.polynomialTriple_triplePolynomial
attribute [local simp] TunnellMap.primitiveDirection_idem
attribute [local simp] TunnellMap.primitiveDirection_negTriple
attribute [local simp] TunnellMap.primitiveDirection_two_vsmul
attribute [local simp] TunnellMap.primitivePartTriple_negTriple
attribute [local simp] TunnellMap.primitivePartTriple_two_vsmul
attribute [local simp] TunnellMap.qForm_aLift
attribute [local simp] TunnellMap.qForm_bLift
attribute [local simp] TunnellMap.qForm_tau
attribute [local simp] TunnellMap.qForm_vsmul
attribute [local simp] TunnellMap.reduceFrame_z
attribute [local simp] TunnellMap.representativeEdgeKey_neg_source
attribute [local simp] TunnellMap.representativeEdgeKey_neg_target
attribute [local simp] TunnellMap.residualSourceLift_neg
attribute [local simp] TunnellMap.residualTargetLift_neg
attribute [local simp] TunnellMap.signActA_neg_one
attribute [local simp] TunnellMap.signActA_one
attribute [local simp] TunnellMap.signActB_neg_one
attribute [local simp] TunnellMap.signActB_one
attribute [local simp] TunnellMap.tripleContent_negTriple
attribute [local simp] TunnellMap.tripleContent_orientDirection
attribute [local simp] TunnellMap.tripleContent_primitiveDirection
attribute [local simp] TunnellMap.tripleContent_primitivePartTriple
attribute [local simp] TunnellMap.tripleLexLtExec_iff
attribute [local simp] TunnellMap.triplePolynomial_coeff_one
attribute [local simp] TunnellMap.triplePolynomial_coeff_two
attribute [local simp] TunnellMap.triplePolynomial_coeff_zero
attribute [local simp] TunnellMap.triplePolynomial_negTriple
attribute [local simp] TunnellMap.triplePolynomial_vsmul


attribute [local simp] TunnellChallenge.sourceLift_bridge
attribute [local simp] TunnellChallenge.targetLift_bridge
attribute [local simp] TunnellChallenge.registeredResidualMatching_orbit_apply
attribute [local simp] TunnellChallenge.registeredResidualMatching_orbit_symm
attribute [local simp] TunnellChallenge.registeredResidualMatching_target_rep

set_option autoImplicit true
open TunnellChallenge
set_option maxHeartbeats 1000000
open Polynomial
namespace TunnellChallenge
theorem _root_.solution {n : ℤ} (hodd : Odd n) (hpos : 0 < n)
    (hsq : Squarefree n)
    (hbalance : Nat.card (BRep n) = 2 * Nat.card (ARep n)) :
    ∃ M : CanonicalB n ≃ CanonicalA n,
      StableResidualMatching M ∧
        (∀ N : CanonicalB n ≃ CanonicalA n,
          StableResidualMatching N → N = M) ∧
        ∀ s : CanonicalB n,
          tunnellMap hodd hpos hsq hbalance s.1.1.1 =
              (preferredTarget s.1 (M s).1).1 ∧
            tunnellMap hodd hpos hsq hbalance (negBResidual s.1).1.1 =
              (preferredTarget (negBResidual s.1) (M s).1).1 := by
  let M := registeredResidualMatching hodd hpos hbalance
  refine ⟨M, registeredResidualMatching_stable hodd hpos hbalance,
    ?_, ?_⟩
  · intro N hN
    exact registeredResidualMatching_unique hodd hpos hbalance N hN
  intro s
  constructor
  · apply (aEquiv n).injective
    rw [tunnellMap_residual_value]
    change _ = (arEquiv n (preferredTarget s.1 (M s).1)).1
    apply congrArg Subtype.val
    rw [preferredTarget_bridge hpos]
    rw [TunnellMap.canonicalResidualMapOf_eq_signedPartner,
      TunnellMap.signedPartner_eq_preferredTarget]
    change TunnellMap.preferredTarget (brEquiv n s.1)
        (TunnellMap.canonicalAResidualRepresentative hpos
          (TunnellMap.residualOrbitMatching hpos
            (coreResidualOrbitCardEq hodd hpos hbalance)
              ((TunnellMap.bResidualInvolution n).orbit (brEquiv n s.1)))) =
      TunnellMap.preferredTarget (brEquiv n s.1) (arEquiv n (M s).1)
    rw [show arEquiv n (M s).1 =
        TunnellMap.canonicalAResidualRepresentative hpos
          (TunnellMap.residualOrbitMatching hpos
            (coreResidualOrbitCardEq hodd hpos hbalance)
              ((TunnellMap.bResidualInvolution n).orbit (brEquiv n s.1))) by
      simpa [M] using registeredResidualMatching_target_rep hodd hpos hbalance s]
  · apply (aEquiv n).injective
    rw [tunnellMap_residual_value]
    change _ = (arEquiv n (preferredTarget (negBResidual s.1) (M s).1)).1
    apply congrArg Subtype.val
    rw [preferredTarget_bridge hpos]
    rw [TunnellMap.canonicalResidualMapOf_eq_signedPartner,
      TunnellMap.signedPartner_eq_preferredTarget]
    rw [brEquiv_neg]
    have horbit : (TunnellMap.bResidualInvolution n).orbit
        (TunnellMap.negBResidual (brEquiv n s.1)) =
      (TunnellMap.bResidualInvolution n).orbit (brEquiv n s.1) :=
      (TunnellMap.bResidualInvolution n).orbit_neg (brEquiv n s.1)
    rw [horbit]
    rw [show arEquiv n (M s).1 =
        TunnellMap.canonicalAResidualRepresentative hpos
          (TunnellMap.residualOrbitMatching hpos
            (coreResidualOrbitCardEq hodd hpos hbalance)
              ((TunnellMap.bResidualInvolution n).orbit (brEquiv n s.1))) by
      simpa [M] using registeredResidualMatching_target_rep hodd hpos hbalance s]
end TunnellChallenge
