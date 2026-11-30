-- Prove2me | solution 1 for GlobalTheory.homStab_GL_inj_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:58:36.93666+00:00
-- url     : https://prove2.me/submissions/01a68948-0e6a-44a7-b0a9-abf36018141f

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_88.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_QuillenStabilisationInjectiveBottom
import Definitions.hex_b5.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SplitSeqFirstPageIsoAndDifferential
import Definitions.hex_2a.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SplitSequenceRepComplexExact
import Definitions.hex_d5.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SplitSeqExactAtOfTwoMulAddStableRangeLe
import Definitions.hex_7d.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_GroupHomologyGLStabInjectiveOfStableRangeInducti
import Theorems.hex_e9.hex_7f.Thm_GlobalTheory_T_quillen_stabilisation_injective_bottom
import Theorems.hex_ba.hex_dc.Thm_GlobalTheory_T_splitSeq_exactAt_of_two_mul_add_stableRange_le
import Theorems.hex_5c.hex_96.Thm_GlobalTheory_T_splitSeq_firstPage_iso_and_differential
import Theorems.hex_19.hex_e3.Thm_GlobalTheory_T_splitSequence_rep_complex_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s → ∀ i : ℕ, (∀ q m m' (h : m ≤ m'), q < i → m' = m + 1 → (2 * q + s + 1 ≤ m → Function.Surjective (grpHMap (stab R m m' h) q).hom) ∧ (2 * q + s + 2 ≤ m → Function.Injective (grpHMap (stab R m m' h) q).hom)) → ∀ m m' (h : m ≤ m'), m' = m + 1 → 2 * i + s + 2 ≤ m → Function.Injective (grpHMap (stab R m m' h) i).hom := by
  intro R _ s hs i ih m m' h hm hi
  subst hm
  obtain ⟨e, he, hed⟩ := GlobalTheory.T.splitSeq_firstPage_iso_and_differential R s hs (m + 1)
  obtain ⟨hdd, hsurj, hex⟩ := GlobalTheory.T.splitSequence_rep_complex_exact R (m + 1)
  have key := GlobalTheory.T.quillen_stabilisation_injective_bottom ℤ (GL (Fin (m + 1)) R) i (splitRep R (m + 1)) (splitD R (m + 1)) hdd
    (hsurj (GlobalTheory.T.splitSeq_exactAt_of_two_mul_add_stableRange_le R s hs (m + 1) 0 (by omega)))
    (fun p hp => hex p (GlobalTheory.T.splitSeq_exactAt_of_two_mul_add_stableRange_le R s hs (m + 1) (p + 1) (by omega)))
    (fun p q => grpH (GL (Fin (m + 1 - p)) R) q) e
    (fun p q => grpHMap (stab R (m + 1 - (p + 1)) (m + 1 - p) (by omega)) q)
    (fun p q hp => he p q (by omega))
    (fun p q hp => hed p q (by omega))
    (fun p q hp h2 hpq => (ih q (m + 1 - (p + 1)) (m + 1 - p) (by omega) (by omega) (by omega)).2 (by omega))
    (fun p q hp h4 hpq => (ih q (m + 1 - (p + 1)) (m + 1 - p) (by omega) (by omega) (by omega)).1 (by omega))
  exact key
end GlobalTheory
