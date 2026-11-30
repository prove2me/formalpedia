-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_inert_pow_58c182ac7ab9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:12:24.430064+00:00
-- url     : https://prove2.me/submissions/78fc8d65-7896-416b-80a1-24fd70b90478

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_59.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPInert
import Theorems.hex_ac.hex_01.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_pow_snd_514212c14d17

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution {d : IndexData} {φ : Equiv.Perm (Emb d)} (hφ : IsFrobLike d φ)
    (hi : IsInertFrob d φ) (τ : Fin d.f) (n : ℕ) :
    rankLie d ((φ ^ (n + 1)) (τ, false)) = if Odd n then d.j else d.N - d.j := by
  unfold rankLie
  rw [inertFrob_pow_snd hφ hi]
  by_cases h : Odd n <;> simp [h, Nat.odd_add_one]
end GroundTheory.Heights₂.Heights.TheoremB
