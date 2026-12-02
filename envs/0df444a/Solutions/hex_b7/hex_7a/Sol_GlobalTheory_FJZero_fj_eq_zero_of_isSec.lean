-- Prove2me | solution 1 for GlobalTheory.FJZero.fj_eq_zero_of_isSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:18:22.125154+00:00
-- url     : https://prove2.me/submissions/d3373989-322d-4631-b2f3-c7a22354d139

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Theorems.hex_d8.hex_c5.Thm_GlobalTheory_FJZero_fj_eq_zero_of_hasSum_ne
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
import Theorems.hex_43.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_cR_add
import Theorems.hex_1d.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_flow_real_mem_dom
import Theorems.hex_aa.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_sec_periodic
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.FD
open scoped Pointwise
open GlobalTheory GlobalTheory.FJZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FJZero
theorem _root_.solution (X : Data E r) (la : Wt X.Ψ r) (Q : Frame X.Ψ r → ℂ)
    (hsec : X.IsSec la Q) {ξ : Fin r → E} (hξ : X.IsIso ξ) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    {ι : Type*} [Countable ι] (A : ι → ℂ) (hA : Summable fun i => ‖A i‖) (ν : ι → X.Ψ → ℝ)
    (hs : ∀ s : X.Ψ → ℝ,
      HasSum (fun i => A i * cexp (4 * Real.pi * I * ∑ τ, (ν i τ : ℂ) * s τ))
        (Q (X.flow ξ (fun τ => (s τ : ℂ)) x)))
    (μ : X.Ψ → ℝ) (hν : ∀ i, A i ≠ 0 → ν i ≠ μ) : X.fj la ξ μ Q x = 0 := by
  refine fj_eq_zero_of_hasSum_ne X la ξ x Q A hA ν hs (fun p hp s => ?_) μ hν
  have h1 : X.flow ξ (fun τ => ((s + p) τ : ℂ)) x =
      X.flow ξ (TransvectionPeriodicity.cR X p) (X.flow ξ (TransvectionPeriodicity.cR X s) x) := by
    rw [EmbeddingHermitianPairs.flow_flow X hξ.2.1, ← TransvectionPeriodicity.cR_add, add_comm s p]
    rfl
  rw [h1, TransvectionPeriodicity.sec_periodic X la Q hsec hξ.1 hξ.2.1 hp _
    (TransvectionPeriodicity.flow_real_mem_dom X hξ.2.1 s x hx)]
  rfl
end GlobalTheory.FJZero
