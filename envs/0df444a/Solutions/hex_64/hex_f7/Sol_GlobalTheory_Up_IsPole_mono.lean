-- Prove2me | solution 1 for GlobalTheory.Up.IsPole.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:55:25.179795+00:00
-- url     : https://prove2.me/submissions/3cf0ec42-0510-42f5-b237-2574d5937f21

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_41.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradFPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_8a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneLeMinorOfIsOrth
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory GlobalTheory.Up
variable {r : ℕ} {X : Data E r} {G G' : Subgroup (GL (Fin r) E)} {x0 x : Frame X.Ψ r}
  {κ κ' ε C C' δ : ℝ} {ψ : Frame X.Ψ r → ℝ}
namespace GlobalTheory.Up
namespace IsPole
theorem _root_.solution (h : IsPole X G x0 κ ε C δ ψ) (hG : G' ≤ G) (hκ : κ ≤ κ') (hC : C ≤ C') :
    IsPole X G' x0 κ' ε C' δ ψ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun γ hγ => h1 γ (hG hγ), h2, fun x1 hx1 => ⟨(h3 x1 hx1).1, fun z hz ξ => ?_⟩,
    fun x hx hle => (h4 x hx hle).trans (by linarith),
    fun x hx ha hb => le_trans (by linarith) (h5 x hx ha hb)⟩
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hκ (leviRh_nonneg hx1 hz ξ)))
    ((h3 x1 hx1).2 z hz ξ)
end IsPole
end GlobalTheory.Up
