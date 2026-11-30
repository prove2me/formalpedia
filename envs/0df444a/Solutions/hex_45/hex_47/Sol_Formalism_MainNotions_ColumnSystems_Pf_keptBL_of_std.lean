-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.keptBL_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:54:59.19427+00:00
-- url     : https://prove2.me/submissions/0b963cab-1a20-4aac-bcb9-6fc9168dc408

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Theorems.hex_86.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_upper_level_bound
import Theorems.hex_2b.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_extra_order_le_maximal
import Theorems.hex_bb.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_maximal_order_le_a
import Theorems.hex_18.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_mem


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
variable {s r : ℕ} {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (St : Std C0 Cde CE1 CE2 1 X) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m)
    (hK : Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b) : BLk C0 Cde CE1 CE2 X 0 j b := by
  obtain ⟨hdig, hU, hSt, hX⟩ := hK
  refine ⟨hdig, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hU i hi
    refine ⟨h1, ?_, h3, h4⟩
    rw [add_zero]
    exact h2.trans (kept_upper_level_bound St j b hdig i hi)
  · intro i hi
    obtain ⟨h1, h2, h3, _, h5⟩ := hSt i hi
    refine ⟨h1, h2, h3, ?_⟩
    rw [add_zero]
    exact h5
  · have hoO : (b.oPlus : ℝ) ≤ localOrderCap C0 X := hX.trans (extra_order_le_maximal St j b)
    refine ⟨?_, by rw [add_zero]; exact hoO⟩
    have haP : (X.a : ℝ) ≤ (segAPlus X.TT X.aT j : ℝ) := (St.winA _ (next_mem X.TT j).1).1
    exact_mod_cast hoO.trans ((maximal_order_le_a St).trans haP)
end Formalism.MainNotions.ColumnSystems.Pf
