-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pcEnc_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:25.986958+00:00
-- url     : https://prove2.me/submissions/e8cddaa4-8478-4cf4-a801-9dad2cf861c1

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
theorem _root_.solution {K s : ℕ} {v : Fin K → ℤ} {T : ℤ} (hT : 0 ≤ T) (hv : ∀ i, |v i| ≤ T) (q : Fin (2 * s + 1)) :
    pcEnc K s v q ∈ Finset.Icc (-T) T := by
  unfold pcEnc
  split_ifs with h
  · exact Finset.mem_Icc.2 (abs_le.1 (hv _))
  · exact Finset.mem_Icc.2 ⟨by linarith, hT⟩
end Formalism.MainNotions.ColumnSystems.Pf
