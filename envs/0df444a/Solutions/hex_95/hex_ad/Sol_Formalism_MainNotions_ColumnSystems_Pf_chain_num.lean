-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.chain_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:54.852529+00:00
-- url     : https://prove2.me/submissions/6adf310b-f137-42b3-b7d9-168dae6e8773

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
theorem _root_.solution {B lf θm sx F sA Qm R : ℝ} (h1 : 1 - 3 * B ≤ lf * θm) (hsx : 0 ≤ sx) (hF : 0 ≤ F) (hlf : 0 ≤ lf)
    (hr : θm * sx ≤ Qm * sA) (hQm : 0 ≤ Qm) (hs : lf * (sA * F) ≤ R) : (1 - 3 * B) * (sx * F) ≤ Qm * R := by
  have hsF : 0 ≤ sx * F := mul_nonneg hsx hF
  calc (1 - 3 * B) * (sx * F) ≤ (lf * θm) * (sx * F) := mul_le_mul_of_nonneg_right h1 hsF
    _ = (lf * F) * (θm * sx) := by ring
    _ ≤ (lf * F) * (Qm * sA) := mul_le_mul_of_nonneg_left hr (mul_nonneg hlf hF)
    _ = Qm * (lf * (sA * F)) := by ring
    _ ≤ Qm * R := mul_le_mul_of_nonneg_left hs hQm
end Formalism.MainNotions.ColumnSystems.Pf
