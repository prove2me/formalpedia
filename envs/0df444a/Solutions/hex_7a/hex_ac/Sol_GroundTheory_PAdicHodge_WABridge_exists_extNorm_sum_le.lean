-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_extNorm_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T19:07:09.714528+00:00
-- url     : https://prove2.me/submissions/61f1ead5-b55b-4f26-9836-a49e79c34eb9

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {σ : Set.Ioo (0 : ℝ) 1} (r : Set.Ioc (0 : ℝ) σ) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → (𝓣).RobbaExt σ) :
    ∃ j ∈ s, (𝓣).extNorm σ r (∑ k ∈ s, f k) ≤ (𝓣).extNorm σ r (f j) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, by rw [Finset.sum_singleton]⟩
  | cons a s ha hs ih =>
    obtain ⟨j, hj, hjle⟩ := ih
    rw [Finset.sum_cons]
    rcases le_total ((𝓣).extNorm σ r (f a)) ((𝓣).extNorm σ r (f j)) with h | h
    · exact ⟨j, Finset.mem_cons_of_mem hj, ((𝓣).extNorm_add_le _ _ _).trans (max_le h hjle)⟩
    · exact ⟨a, Finset.mem_cons_self a s,
        ((𝓣).extNorm_add_le _ _ _).trans (max_le le_rfl (hjle.trans h))⟩
end GroundTheory.PAdicHodge.WABridge
