-- Prove2me | solution 1 for GlobalTheory.JumpSets.jb_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:55:18.327226+00:00
-- url     : https://prove2.me/submissions/79eeabeb-0671-4903-808a-af40254aada4

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}
namespace GlobalTheory.JumpSets
theorem _root_.solution (F : JFacts L j ρ) {q : ℚ} (hq : q ∈ lowJ D j ρ) :
    ((D.R.t : ℚ) + 3) / 2 ≤ |q - c0 D| ∧ ((|q - c0 D| : ℚ) : ℝ) ≤ L.etaSz := by
  obtain ⟨a, rfl⟩ := hq
  have e : sz D j ρ - (D.hc ρ).b a + c0 D - c0 D = sz D j ρ - (D.hc ρ).b a := by ring
  rw [e]
  refine ⟨?_, F.low_le a⟩
  by_cases ha : a.1 < j
  · exact le_trans (F.low_pos a ha) (le_abs_self _)
  · have := F.low_neg a (not_lt.mp ha)
    exact le_trans (by linarith) (neg_le_abs _)
end GlobalTheory.JumpSets
