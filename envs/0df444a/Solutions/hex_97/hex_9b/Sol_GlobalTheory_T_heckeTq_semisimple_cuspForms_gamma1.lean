-- Prove2me | solution 1 for GlobalTheory.T.heckeTq_semisimple_cuspForms_gamma1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:19:01.543417+00:00
-- url     : https://prove2.me/submissions/5e10b83c-db1c-49b4-9b63-c8191f88cfce

import Mathlib
import Definitions.hex_83.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
import Theorems.hex_cb.hex_08.Thm_GlobalTheory_HeckeFamilyMatrices_SemisimpleLevelOne_tq_semisimple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N k q : ℕ) (σ : SL(2, ℤ)), 5 ≤ N → 3 ≤ k → q.Prime → ¬ q ∣ N → IsDiam N 1 (q : ZMod N) σ → ∀ (f : CuspForm (CongruenceSubgroup.Gamma1 N) (k : ℤ)) (c : ℂ) (n : ℕ), (fun F => TqF (k : ℤ) q σ F - c • F)^[n] ⇑f = 0 → TqF (k : ℤ) q σ ⇑f = c • ⇑f := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.SemisimpleLevelOne.tq_semisimple | exact GlobalTheory.HeckeFamilyMatrices.SemisimpleLevelOne.tq_semisimple | (intros; apply GlobalTheory.HeckeFamilyMatrices.SemisimpleLevelOne.tq_semisimple <;> assumption)
end _root_.GlobalTheory.T
