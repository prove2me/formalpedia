-- Prove2me | solution 1 for GlobalTheory.LogCris.CupModel.isDPLog_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:08:00.939584+00:00
-- url     : https://prove2.me/submissions/6a32926a-b68b-40e5-9b68-f451b52dc994

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel
namespace GlobalTheory.LogCris.CupModel
theorem _root_.solution {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {v a a' : B}
    (h : IsDPLog δ v a) (h' : IsDPLog δ v a') : a = a' := by
  obtain ⟨-, N, hN, rfl⟩ := h
  obtain ⟨-, N', hN', rfl⟩ := h'
  have key : ∀ (N M : ℕ), N ≤ M → (∀ n, N ≤ n → ((n - 1).factorial : B) * δ.dpow n (v - 1) = 0) →
      ∑ n ∈ Finset.Ico 1 N, (-1) ^ (n + 1) * ((n - 1).factorial : B) * δ.dpow n (v - 1) =
      ∑ n ∈ Finset.Ico 1 M, (-1) ^ (n + 1) * ((n - 1).factorial : B) * δ.dpow n (v - 1) := by
    intro N M hM h
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right hM) fun n hn hn' => ?_
    rw [Finset.mem_Ico] at hn hn'
    rw [mul_assoc, h n (by omega), mul_zero]
  rw [key N (max N N') (le_max_left _ _) hN, key N' (max N N') (le_max_right _ _) hN']
end GlobalTheory.LogCris.CupModel
