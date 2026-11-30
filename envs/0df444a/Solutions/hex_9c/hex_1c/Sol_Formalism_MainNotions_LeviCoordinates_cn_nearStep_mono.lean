-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_nearStep_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:03.223435+00:00
-- url     : https://prove2.me/submissions/52c2fa64-18e8-4d25-a0a3-cbff9002a174

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Theorems.hex_c0.hex_4f.Thm_Formalism_MainNotions_LeviCoordinates_cn_exp_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hDs : 0 ≤ X.Ds) {c₁ c₂ εN : ℝ} (h : c₁ ≤ c₂) {Mod : Set X.I.GA}
    (hP : X.NearStep εN c₂ 1 Mod) : X.NearStep εN c₁ 1 Mod := by
  unfold CData.NearStep at *
  refine le_trans hP (ENNReal.ofReal_le_ofReal ?_)
  have := cn_exp_mono X h
  gcongr
end Formalism.MainNotions.LeviCoordinates
