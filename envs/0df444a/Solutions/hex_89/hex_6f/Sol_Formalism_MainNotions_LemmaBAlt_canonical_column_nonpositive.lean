-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.canonical_column_nonpositive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:23:01.575064+00:00
-- url     : https://prove2.me/submissions/83a2e5d8-afa0-4d71-9fde-904066c40f93

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_7f.hex_5b.Thm_Formalism_MainNotions_LemmaBAlt_column_height_lt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {N n : ℕ} {mu : Fin (N + 1) → Fin n → ℤ} (hd : Dominant (pEnd mu)) {c : ℤ} (hc : ¬ 1 ≤ c) :
    Ican mu c = univ.filter fun m => ¬ c ≤ pEnd mu m := by
  unfold Ican; rw [if_neg hc]
  refine Finset.filter_congr fun m _ => ?_
  rw [← column_height_lt_iff hd c m, not_lt]
end Formalism.MainNotions.LemmaBAlt
