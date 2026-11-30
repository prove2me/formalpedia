-- Prove2me | solution 1 for GlobalTheory.JumpSets.hc_b_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:55:59.597723+00:00
-- url     : https://prove2.me/submissions/ed8f3cb1-0636-4a14-af0b-b3127b109d84

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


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
variable {R : Ranks} (P : HCParam R)
namespace GlobalTheory.JumpSets
theorem _root_.solution : ∀ (i j : ℕ) (hi : i < R.m) (hj : j < R.m), i < j → P.b ⟨i, hi⟩ < P.b ⟨j, hj⟩ := by
  intro i j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
    intro hi hj hij
    have ht : (0 : ℚ) ≤ R.t := by positivity
    have step : P.b ⟨j, by omega⟩ < P.b ⟨j + 1, hj⟩ := by
      have h1 := P.gap_eb ⟨j, by omega⟩ hj
      have h2 := P.gap_be ⟨j, by omega⟩
      linarith
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
    · exact (ih hi (by omega) h).trans step
    · subst h; exact step
end GlobalTheory.JumpSets
