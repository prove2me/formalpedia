-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kapZ_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:24:08.036646+00:00
-- url     : https://prove2.me/submissions/f508d4b8-5608-46f3-9ed9-f40c822af2ed

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_c5.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LogLeOfLeSq
import Theorems.hex_e7.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_ft_prod_letters
import Theorems.hex_a7.hex_51.Thm_Formalism_MainNotions_ColumnSystems_Pf_lgSeg_sum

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
theorem _root_.solution (X : Loc) (h2 : 2 ≤ numSeg X.TT) :
    kapZ X.p X.m X.TT X.aT X.bT = ∑ j, (X.m + 1) * lgSeg X j := by
  rw [← Finset.mul_sum, lgSeg_sum X h2]
  unfold kapZ
  rw [← Finset.mul_sum]
  congr 1
  have := ft_prod_letters (M := Multiplicative ℕ) X.TT X.aT X.bT (fun d => Multiplicative.ofAdd (Nat.log X.p d))
  exact this
end Formalism.MainNotions.ColumnSystems.Pf
