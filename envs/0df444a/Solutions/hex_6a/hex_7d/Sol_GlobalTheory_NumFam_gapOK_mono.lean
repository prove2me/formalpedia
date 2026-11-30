-- Prove2me | solution 1 for GlobalTheory.NumFam.gapOK_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:20:47.16418+00:00
-- url     : https://prove2.me/submissions/c7b111a9-3158-448a-b4ad-baf0c77aef07

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.NumFam
namespace GlobalTheory.NumFam
theorem _root_.solution (k r : ℕ) {h h' : ℝ} (hh : h ≤ h') (H : GapOK k r h) : GapOK k r h' := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have ha : aOf r h ≤ aOf r h' := by
    unfold aOf
    gcongr
  exact ⟨h1, h2.trans hh, h3.trans ha, h4.trans ha⟩
end GlobalTheory.NumFam
