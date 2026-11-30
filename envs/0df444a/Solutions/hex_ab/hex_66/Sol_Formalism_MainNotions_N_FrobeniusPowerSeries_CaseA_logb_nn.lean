-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA.logb_nn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:09.546898+00:00
-- url     : https://prove2.me/submissions/5da27429-0a6b-4041-91e4-b0cb2819281e

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA
theorem _root_.solution (l h : ℕ) (hl : 11 ≤ l) (h1 : 1 ≤ h) : 0 ≤ Real.logb l (2 * (h:ℝ)) := by
  apply Real.logb_nonneg
  · have : (11 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  · have : (1 : ℝ) ≤ h := by exact_mod_cast h1
    linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA
