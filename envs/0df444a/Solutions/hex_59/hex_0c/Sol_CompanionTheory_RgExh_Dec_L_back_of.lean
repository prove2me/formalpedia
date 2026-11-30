-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.back_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:01:18.681591+00:00
-- url     : https://prove2.me/submissions/6b9206ad-6413-4a82-89ed-d109a93bc221

import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_d4.hex_64.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_BackOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L
open CompanionTheory.RgExh
namespace CompanionTheory.RgExh.Dec.L
theorem _root_.solution (hA : Assembly) (h1 : AbsoluteL2Bound) (h2 : Geo) (h3 : LineFormula) (h4 : HaarExists) (h5 : PolyNilPath)
    (h6 : N.RightRule) (h7 : N.LeftRule) (h8 : KRight) (h9 : Growth) (h10 : Pack) : Back :=
  fun h0 => hA h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h0
end CompanionTheory.RgExh.Dec.L
