-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_ZhangLowerX_proof_ff252fb697fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:09.036278+00:00
-- url     : https://prove2.me/submissions/285fe4ae-bc49-4359-8d34-1b7144227797

import Mathlib
import Definitions.hex_08.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsZhangLowerX
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_61.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PZhangLowerX
import Theorems.hex_7e.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_degC_pos_of_isArithVar_one_d04e5db81e25

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo HilbertSamuel.CurvePointsFinite
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace ZhangLowerX
theorem _root_.solution (h : SuccessiveMinimaLowerBound) : ZhangLowerX.Statement := by
  intro K _ ι _ P P0 n A e II hII hP hP0 hs hnef hc hh
  refine h K ι P P0 n A e II hII hP hP0 hs hnef hc fun W hW hPW ↦ ?_
  have hd : (0 : ℝ) < degC W := Nat.cast_pos.2 (degC_pos_of_isArithVar_one hW)
  have h1 := hh W hW hPW
  rwa [IndefiniteRowSideFullHecke.HeightsSet.height, le_div_iff₀ hd] at h1
end ZhangLowerX
end GroundTheory.Heights₂.Heights.LowerBoundFree
