-- Prove2me | solution 1 for GlobalTheory.DivLead.continuousOn_leadM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:38:05.580058+00:00
-- url     : https://prove2.me/submissions/1c61b66d-52b3-4dd1-979f-667adc0aa7c1

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_ba.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NmatZeroMemBor
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_30.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnLeadM
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.DivLead
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.DivLead
theorem _root_.solution {r n δ : ℕ} (X : Data E r) {U : Set (Frame X.Ψ r)}
    {s : Fin n → Frame X.Ψ r → ℂ} {w : Frame X.Ψ r → ℂ} {t : Fin δ → Frame X.Ψ r → ℂ}
    (hs : ∀ k, ContinuousOn (s k) U) (hw : ContinuousOn w U) (ht : ∀ k, ContinuousOn (t k) U)
    (T a : ℕ) (cc : (Fin n → ℕ) → Fin δ → ℂ) : ContinuousOn (leadM X s w t T a cc) U := by
  unfold leadM monoM
  refine continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun k _ => ?_
  exact ((continuousOn_const.mul
    (continuousOn_finsetProd _ fun q _ => (hs q).pow _)).mul (hw.pow _)).mul (ht k)
end GlobalTheory.DivLead
