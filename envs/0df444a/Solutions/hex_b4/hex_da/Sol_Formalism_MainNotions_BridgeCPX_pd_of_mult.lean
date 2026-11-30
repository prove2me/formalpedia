-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.pd_of_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:05.608136+00:00
-- url     : https://prove2.me/submissions/c5af9313-72d6-4037-82e0-39bb4d6a783c

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_e7.hex_18.Thm_Formalism_MainNotions_BridgeCPX_pd_of
import Theorems.hex_db.hex_12.Thm_Formalism_MainNotions_BridgeCPX_HCAdmDS_of_mult
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_18.hex_34.Thm_Formalism_NuclearRankWeightBounds_Top_decay


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) {cD C₁ : ℝ} (hc : 0 < cD) (hc8 : cD ≤ 1 / 8) (hC1 : 120 ≤ C₁)
    (h2 : PlaceDegreeData.admF2 Fm) (h1 : PlaceDegreeData.FamilyDiscreteSeriesDecay Fm) (h : HCMultDS) : ∀ x (i : Fm.Ix x), PX.decay (Fm.D x i) cD C₁ :=
  pd_of Fm hc hc8 hC1 h2 h1 (HCAdmDS_of_mult h)
end Formalism.MainNotions.BridgeCPX
