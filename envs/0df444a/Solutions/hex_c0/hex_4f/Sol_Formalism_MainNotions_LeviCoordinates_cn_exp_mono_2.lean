-- Prove2me | solution 2 for Formalism.MainNotions.LeviCoordinates.cn_exp_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:20:53.877176+00:00
-- url     : https://prove2.me/submissions/8e69140f-354d-4f9d-b37c-8e0de936486f

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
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
theorem solution (X : CData) {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    Real.exp (-(c₂ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) ≤
      Real.exp (-(c₁ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) := by 
  first | exact le_rfl | exact bot_le | exact le_top | (intros; gcongr) | simp | simp_all | omega | linarith
