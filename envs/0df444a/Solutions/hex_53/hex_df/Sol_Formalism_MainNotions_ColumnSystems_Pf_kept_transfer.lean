-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:06:45.348853+00:00
-- url     : https://prove2.me/submissions/169953b0-0bd8-4ef2-be96-74b6fa379f6f

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_9c.hex_75.Thm_Formalism_MainNotions_ColumnSystems_Pf_sg_le_of_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hH : 1 ≤ H) (h : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT))
    (b : SegBlock (segS X.TT j) X.m) (aTop aTop' : Fin (segS X.TT j) → ℕ) (ha : ∀ i, (X.a : ℝ) ≤ aTop' i)
    (hd : DigitsOK X.p (X.seg C0 CE1 CE2 j) aTop' b) (hK : Kept X.p X.m (X.seg C0 CE1 CE2 j) aTop b) :
    Kept X.p X.m (X.seg C0 CE1 CE2 j) aTop' b := by
  obtain ⟨_, hU, hS, hO⟩ := hK
  refine ⟨hd, hU, fun i hi => ?_, hO⟩
  obtain ⟨s1, s2, _, s4, s5⟩ := hS i hi
  exact ⟨s1, s2, sg_le_of_std hH h j b aTop' ha hd i s5, s4, s5⟩
end Formalism.MainNotions.ColumnSystems.Pf
