-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.gen_always
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:18.296886+00:00
-- url     : https://prove2.me/submissions/752f9790-db3c-451c-b863-be282e59bc65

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
import Theorems.hex_f1.hex_9d.Thm_Formalism_MainNotions_LiftingTheory_gen_ceil_eq
import Theorems.hex_82.hex_81.Thm_Formalism_RepresentationBoundsCohomology_N2_descent_cost_all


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (l s H r : ℕ) (c : ℝ) (hl : 3 ≤ l) (hs : s ≤ H)
    (hr : (r : ℝ) ≤ (s : ℝ) * l / ((l : ℝ) - 1) ^ 2 + c) :
    ((⌈(s : ℝ) / ((l : ℝ) - 1)⌉₊ : ℕ) : ℝ) ≤ (H : ℝ) / ((l : ℝ) - 1) + 1 ∧
    ((⌈(s : ℝ) / ((l : ℝ) - 1)⌉₊ + r : ℕ) : ℝ) ≤
      (H : ℝ) * (2 * l - 1) / ((l : ℝ) - 1) ^ 2 + c + 1 := by
  have h := Formalism.RepresentationBoundsCohomology.N2.descent_cost_all.2.2.2.2.2.2.2.2.2.2.1 l s H c (r : ℝ) hl hs hr
  rw [gen_ceil_eq l s hl]
  refine ⟨h.1, ?_⟩
  push_cast
  exact h.2
end Formalism.MainNotions.LiftingTheory
