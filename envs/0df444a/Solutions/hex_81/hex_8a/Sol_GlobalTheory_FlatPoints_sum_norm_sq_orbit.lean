-- Prove2me | solution 1 for GlobalTheory.FlatPoints.sum_norm_sq_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:11:30.26444+00:00
-- url     : https://prove2.me/submissions/ddd2ded6-4bc8-41cc-bdf7-d7ac9ef4ab38

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_c5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfLeSumPnormSq
import Definitions.hex_ee.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallySplit
import Definitions.hex_fe.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumNormSqOrbit
import Theorems.hex_84.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_chi_norm
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory GlobalTheory.FlatPoints
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.FlatPoints
theorem _root_.solution {r : ℕ} (X : Data E r) (la : Wt X.Ψ r) {N : ℕ}
    (P : Fin N → Frame X.Ψ r → ℂ) (hP : ∀ k, X.IsSec la (P k)) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ)
    {x b : Frame X.Ψ r} (hx : x ∈ X.dom) (hb : b ∈ Bor X.Ψ r) :
    ∑ k, ‖P k (lact γ (rmul x b))‖ ^ 2 = ‖bchar la b‖ ^ 2 * ∑ k, ‖P k x‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hP k).2.2 γ hγ _ (OntoS.dom_rmul X hx hb), (hP k).2.1 x hx b hb, norm_mul, norm_mul,
    OntoE.chi_norm X la hγ, one_mul, mul_pow]
end GlobalTheory.FlatPoints
