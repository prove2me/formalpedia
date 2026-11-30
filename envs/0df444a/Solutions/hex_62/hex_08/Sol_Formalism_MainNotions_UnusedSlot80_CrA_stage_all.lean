-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.CrA.stage_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:40:35.478571+00:00
-- url     : https://prove2.me/submissions/486059c3-142a-45da-8b1a-f1769a8697a0

import Mathlib
import Definitions.hex_3f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_StageStep
import Theorems.hex_fa.hex_09.Thm_Formalism_MainNotions_UnusedSlot80_CrA_stage_top
import Theorems.hex_20.hex_de.Thm_Formalism_MainNotions_UnusedSlot80_CrA_stage_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrA
variable {K : Type*} [Field K] {d : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.CrA
theorem _root_.solution (G : ℤ → Submodule K (Fin d → K)) (hG : Antitone G) (hi : ℤ) :
    ∀ u ≤ hi, PiLocalization₂ G hi u := by
  have key : ∀ k : ℕ, PiLocalization₂ G hi (hi - k) := by
    intro k
    induction k with
    | zero => simpa using stage_top G hi
    | succ k ih =>
      refine stage_step G hG hi (hi - ((k + 1 : ℕ) : ℤ)) (by push_cast; omega) ?_
      have e : hi - ((k + 1 : ℕ) : ℤ) + 1 = hi - (k : ℤ) := by push_cast; ring
      rw [e]
      exact ih
  intro u hu
  have h := key (hi - u).toNat
  rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at h
end Formalism.MainNotions.UnusedSlot80.CrA
