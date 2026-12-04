-- Prove2me | solution 1 for GlobalTheory.TripleGal.galois_hypotheses_of_attached
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:34:12.966432+00:00
-- url     : https://prove2.me/submissions/e8ddba05-d829-48cb-9030-7077500fb399

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstAdmissibilityAtOfPartsStatement
import Definitions.hex_06.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Adm8AtOfUnramifiedHeckeStatement
import Definitions.hex_3f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobDualOfAttachedStatement
import Definitions.hex_23.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkFrobOfAttachedStatement
import Definitions.hex_f3.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeOfAttachedStatement
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsGoodOfAttachedStatement
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PureOfAttachedStatement
import Definitions.hex_80.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfAttachedStatement
import Definitions.hex_fa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjDualCharpolyOfSplitFrobeniusDenseStatement
import Definitions.hex_57.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateNegativeJumpCountOfGoodHodgeJumpsStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAtTypePrimesStatement
import Definitions.hex_9c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDecompositionInvariantsAboveLOfNoHodgeJumpStatement
import Definitions.hex_f9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvTateDualStatement
import Definitions.hex_71.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDecompositionInvariantsAuxiliaryPrimeStatement
import Definitions.hex_53.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoHodgeJumpOfGoodJumpMultisetStatement
import Definitions.hex_bb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAwayOfPureStatement
import Definitions.hex_86.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeOfConjDualCharpolyStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHypothesesOfAttached
import Theorems.hex_36.hex_19.Thm_GlobalTheory_TripleGal_noInv_all_places
import Theorems.hex_63.hex_31.Thm_GlobalTheory_T_characterTwistExists_of_unrRho_of_hkFrob
import Theorems.hex_14.hex_d8.Thm_GlobalTheory_T_conjDualCharpoly_of_splitFrobenius_dense
import Theorems.hex_6a.hex_e3.Thm_GlobalTheory_T_conjugateNegativeJumpCount_of_goodHodgeJumps
import Theorems.hex_fc.hex_7a.Thm_GlobalTheory_T_frobDual_of_attached
import Theorems.hex_1b.hex_1b.Thm_GlobalTheory_T_hkFrob_of_attached
import Theorems.hex_e5.hex_b5.Thm_GlobalTheory_T_hodge_of_attached
import Theorems.hex_3e.hex_91.Thm_GlobalTheory_T_isotypicValuationAtRing_of_unrRho_hodgeL_noInv_negCount
import Theorems.hex_b1.hex_b3.Thm_GlobalTheory_T_jumps_good_of_attached
import Theorems.hex_58.hex_ee.Thm_GlobalTheory_T_noHodgeJump_of_goodJumpMultiset
import Theorems.hex_0a.hex_45.Thm_GlobalTheory_T_selfDual_lattice_of_conjDualCharpoly
import Theorems.hex_6b.hex_46.Thm_GlobalTheory_T_unramified_of_attached


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.TripleGal
namespace GlobalTheory.TripleGal
theorem _root_.solution : ∀ (D : D7) (bkP : BlochKatoReduction.BK D), GlobalTheory.TypeLeaf.FrobDense D → (∀ i, D.ntw.NonzeroIndexPlace i → (∃ AI, Nonempty (LocTied (D.ntw.l i) (D.loc (D.ntw.l i)) AI))) → BlochKatoReduction.adm2 D → (∀ i, D.ntw.NonzeroIndexPlace i → ∀ s, TripleAtt D.naut bkP i s) → BlochKatoReduction.adm1 bkP ∧ BlochKatoReduction.adm8 D ∧ ∀ i, D.ntw.NonzeroIndexPlace i → True ∧ ∀ s : D.ntw.Sig i, SelfDual i s ∧ NoJump bkP i s := by
  intro D bkP hF hT h2 hA
  have hJ : ∀ i, D.ntw.NonzeroIndexPlace i → ∀ s, NoJump bkP i s := fun i hi s => by
    obtain ⟨ι, J, h, h'⟩ := GlobalTheory.T.jumps_good_of_attached D bkP i s (hA i hi s)
    exact GlobalTheory.T.noHodgeJump_of_goodJumpMultiset D bkP i s ι J (GlobalTheory.T.hodge_of_attached D bkP i s (hA i hi s)) h h'
  refine ⟨fun i hi s => ?_, fun i hi s => ?_, fun i hi => ⟨trivial, fun s => ⟨?_, hJ i hi s⟩⟩⟩
  · obtain ⟨ι, J, h, h'⟩ := GlobalTheory.T.jumps_good_of_attached D bkP i s (hA i hi s)
    exact GlobalTheory.T.isotypicValuationAtRing_of_unrRho_hodgeL_noInv_negCount D bkP i s (GlobalTheory.T.unramified_of_attached D bkP i s (hA i hi s)) (GlobalTheory.T.hodge_of_attached D bkP i s (hA i hi s))
      (noInv_all_places D bkP i s (hT i hi) (h2 i hi s) (hA i hi s) (hJ i hi s))
      (GlobalTheory.T.conjugateNegativeJumpCount_of_goodHodgeJumps D bkP i s ι J (GlobalTheory.T.hodge_of_attached D bkP i s (hA i hi s)) h h')
  · exact GlobalTheory.T.characterTwistExists_of_unrRho_of_hkFrob D i s (GlobalTheory.T.unramified_of_attached D bkP i s (hA i hi s)) (GlobalTheory.T.hkFrob_of_attached D bkP i s (hA i hi s))
  · exact GlobalTheory.T.selfDual_lattice_of_conjDualCharpoly D i s (h2 i hi s) (GlobalTheory.T.conjDualCharpoly_of_splitFrobenius_dense D hF i s (GlobalTheory.T.frobDual_of_attached D bkP i s (hA i hi s)))
end GlobalTheory.TripleGal
