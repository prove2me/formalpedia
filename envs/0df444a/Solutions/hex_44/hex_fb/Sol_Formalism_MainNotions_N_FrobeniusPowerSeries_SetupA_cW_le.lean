-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.cW_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:25:15.861621+00:00
-- url     : https://prove2.me/submissions/b32c0ba8-d297-47b2-8715-7e3a4d85db76

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (h η H : ℕ) (hη : η + 1 ≤ h) (hH : H ≤ h + η) :
    (cW l H : ℝ) ≤ 2 + Real.logb l (2 * (h : ℝ)) := by
  have ht : (11:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl
  have hl' : (1:ℝ) < l := by linarith
  have hH0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have hlog0 : 0 ≤ Real.logb l ((H:ℝ) + 1) := Real.logb_nonneg hl' (by linarith)
  have hle : (H:ℝ) + 1 ≤ 2 * (h:ℝ) := by
    have : H + 1 ≤ 2 * h := by omega
    exact_mod_cast this
  have hmono := Real.logb_le_logb_of_le hl' (by linarith) hle
  have hceil := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 1 + Real.logb l ((H:ℝ) + 1) by linarith)
  unfold cW
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
