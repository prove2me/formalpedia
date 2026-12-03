-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.closed_form_iff_threshold_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:59.99916+00:00
-- url     : https://prove2.me/submissions/61861dff-f4fe-40e1-aaa9-504015eed359

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.WeaklyAdmissibleFiltrations Module
open Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution : RealisationStatementAll ↔ ∃ C₁ C₀ : ℝ, ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (C C₂ : ℝ), C₀ ≤ C₂ → Stmt D HW F Cm C C₁ C₂ := by
  constructor
  · rintro ⟨C₁, C₀, h⟩
    exact ⟨C₁, C₀, fun D HW F Cm C C₂ hC₂ hA =>
      ⟨(h D HW F Cm C hA).1, (h D HW F Cm C hA).2 C₂ hC₂⟩⟩
  · rintro ⟨C₁, C₀, h⟩
    exact ⟨C₁, C₀, fun D HW F Cm C hA =>
      ⟨(h D HW F Cm C C₀ le_rfl hA).1, fun C₂ hC₂ => (h D HW F Cm C C₂ hC₂ hA).2⟩⟩
end Formalism.MainNotions.WachCoordinates
