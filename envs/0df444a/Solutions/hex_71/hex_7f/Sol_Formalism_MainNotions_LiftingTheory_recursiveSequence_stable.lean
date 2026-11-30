-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.recursiveSequence_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:26.278136+00:00
-- url     : https://prove2.me/submissions/9e355b23-63cd-48f5-845d-79ebdb31ff79

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Finset
variable {α : Type} (Q : ℕ → (ℕ → α) → Prop) (a : α) (h1 : ∀ c : ℕ → α, c 0 = a → Q 1 c)
  (hstep : ∀ R : ℕ, 1 ≤ R → ∀ c : ℕ → α, Q R c → ∃ e, Q (R + 1) (Function.update c R e))
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (n r : ℕ) (hr : r ≤ n) : (h3F Q a h1 hstep n).1 r = (h3F Q a h1 hstep r).1 r := by
  induction n with
  | zero =>
    have : r = 0 := by omega
    rw [this]
  | succ n ih =>
    rcases Nat.lt_or_ge r (n + 1) with h | h
    · have e : (h3F Q a h1 hstep (n + 1)).1 r = (h3F Q a h1 hstep n).1 r := by
        change Function.update _ _ _ r = _
        rw [Function.update_of_ne (by omega)]
      rw [e, ih (by omega)]
    · have : r = n + 1 := by omega
      rw [this]
end Formalism.MainNotions.LiftingTheory
