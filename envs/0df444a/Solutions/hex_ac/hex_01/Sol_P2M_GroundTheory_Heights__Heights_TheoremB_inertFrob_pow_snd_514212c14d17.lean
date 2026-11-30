-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_pow_snd_514212c14d17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:34:15.896066+00:00
-- url     : https://prove2.me/submissions/43716c61-655b-445e-af84-d6ec6da07f0d

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_59.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPInert
import Theorems.hex_22.hex_31.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_snd_483ed38ccdf9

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
    (hi : IsInertFrob d φ) (e : Emb d) (n : ℕ) : ((φ ^ n) e).2 = (e.2 ^^ decide (Odd n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, inertFrob_snd hφ hi, ih]
    cases e.2 <;> by_cases h : Odd n <;> simp [h, Nat.odd_add_one]
end GroundTheory.Heights₂.Heights.TheoremB
