-- Prove2me | solution 1 for GlobalTheory.FockAlg.harmonic_homog_of_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:31:04.92869+00:00
-- url     : https://prove2.me/submissions/89dec62c-5af7-4a20-a9c0-760ee48319da

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Theorems.hex_9a.hex_5a.Thm_GlobalTheory_FockSeq_emb_injective
import Theorems.hex_d5.hex_2b.Thm_GlobalTheory_FockSeq_isFockIsometry_embedding
import Theorems.hex_2f.hex_56.Thm_GlobalTheory_JointHarm_IsSide_homog_of_type
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_JointHarm_isSide_one
import Theorems.hex_5f.hex_12.Thm_GlobalTheory_JointHarm_isSide_two
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_JointHarm_mem_harm1
import Theorems.hex_76.hex_45.Thm_GlobalTheory_JointHarm_mem_harm2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.FockAlg
open GlobalTheory.JointHarm GlobalTheory.FockSeq
namespace GlobalTheory.FockAlg
theorem _root_.solution : ∀ (p q r s : ℕ),
    (∀ (μ : Ix p q → ℚ) (P : Pol p q r s), P ≠ 0 → OfType (fockAct1 p q r s) μ P →
      P ∈ harm1 p q r s →
      ∃ d : ℕ, (d : ℚ) = degW (cPair r s) μ ∧ P ∈ homog (Ix p q × Ix r s) d) ∧
    (∀ (μ : Ix r s → ℚ) (P : Pol p q r s), P ≠ 0 → OfType (fockAct2 p q r s) μ P →
      P ∈ harm2 p q r s →
      ∃ d : ℕ, (d : ℚ) = degW (cPair p q) μ ∧ P ∈ homog (Ix p q × Ix r s) d) :=
  fun _ _ _ _ =>
    ⟨fun _ P h0 ht hh => isSide_one.homog_of_type isFockIsometry_embedding emb_injective
        Function.bijective_id h0 ht ((mem_harm1 P).1 hh),
      fun _ P h0 ht hh => isSide_two.homog_of_type isFockIsometry_embedding emb_injective
        Prod.swap_bijective h0 ht ((mem_harm2 P).1 hh)⟩
end GlobalTheory.FockAlg
