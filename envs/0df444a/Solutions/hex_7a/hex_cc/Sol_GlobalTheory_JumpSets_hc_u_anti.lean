-- Prove2me | solution 1 for GlobalTheory.JumpSets.hc_u_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:56:02.339998+00:00
-- url     : https://prove2.me/submissions/e5918238-1420-4053-afa5-6f3149397f40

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
theorem _root_.solution : ∀ (i j : ℕ) (hi : i < R.k) (hj : j < R.k), i < j → P.u ⟨j, hj⟩ < P.u ⟨i, hi⟩ := by
  intro i j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
    intro hi hj hij
    have step : P.u ⟨j + 1, hj⟩ < P.u ⟨j, by omega⟩ :=
      lt_trans (P.v_gt_u ⟨j, by omega⟩) (P.u_gt_v ⟨j, by omega⟩)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
    · exact step.trans (ih hi (by omega) h)
    · subst h; exact step
end GlobalTheory.JumpSets
