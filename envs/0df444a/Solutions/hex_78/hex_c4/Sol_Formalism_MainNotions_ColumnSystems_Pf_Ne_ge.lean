-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Ne_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:41:22.085346+00:00
-- url     : https://prove2.me/submissions/a4a6268c-001c-4ce4-a1d3-388c780df353

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts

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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (q n : ℕ) (hq : 2 ≤ q) : (q : ℝ) ^ n ≤ gaussianNumber q (n + 1) := by
  unfold gaussianNumber
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  rw [le_div_iff₀ hpos]
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by linarith)
  have e : (q : ℝ) ^ n * ((q : ℝ) - 1) = (q : ℝ) ^ (n + 1) - (q : ℝ) ^ n := by ring
  rw [e]
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
