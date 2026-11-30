-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.flatW_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:25:05.18105+00:00
-- url     : https://prove2.me/submissions/c47c65b1-72c3-47c6-9144-57b4f427d9fc

import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {n' : ℕ} (m : ℕ) {TT : Finset (Fin n')} (A B : TT → ℕ) : IsDominant (flatW (m + 1) A B) := by
  intro s i j hij
  unfold flatW
  split_ifs with hs h1 h2 h3 h4 h5 h6 h7 <;> first | omega | skip
  all_goals
    first
    | (exfalso
       subst_vars
       first
       | exact absurd (Fin.le_zero_iff.1 hij) (by assumption)
       | exact absurd (le_antisymm (Fin.le_last _) hij) (by assumption))
end Formalism.MainNotions.flipOneThree.Pf
