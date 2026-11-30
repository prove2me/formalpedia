-- Prove2me | solution 1 for GlobalTheory.T.heckeTqRepresentatives_right_mul_permutes_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:23.442453+00:00
-- url     : https://prove2.me/submissions/81ce5270-cf19-4193-a689-03cfa3582630

import Mathlib
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesRightMulPermutesCosets
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_2e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesRightMulPermutesCosetsStatement
import Theorems.hex_af.hex_f0.Thm_GlobalTheory_TqPerm_tqFam_perm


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
theorem _root_.solution : ∀ (N l q : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → q.Prime → ¬ q ∣ N * l → ∀ σ : SL(2, ℤ), IsDiam N l (q : ZMod N) σ → ∀ γ : Lev N l, ∃ π : Equiv.Perm (Fin (q + 1)), ∀ i, ∃ γ' : Lev N l, tqFam q σ i * mat γ = mat γ' * tqFam q σ (π i) := by
  first | exact @GlobalTheory.TqPerm.tqFam_perm | exact GlobalTheory.TqPerm.tqFam_perm | (intros; apply GlobalTheory.TqPerm.tqFam_perm <;> assumption)
end _root_.GlobalTheory.T
