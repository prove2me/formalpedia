-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_NbarChartSemipos_hyps_inhabited_8622beb76791
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:18:46.919206+00:00
-- url     : https://prove2.me/submissions/c9edc5db-3c1b-4e70-ad77-3506655181f4

import Mathlib
import Definitions.hex_e5.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesGeo
import Definitions.hex_39.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLevi
import Definitions.hex_d0.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarChartSemipos
import Theorems.hex_b2.hex_62.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
namespace NbarChartSemipos
theorem _root_.solution {c : ℝ} (hc : 0 < c) :
    ∃ t δ : ℝ, 0 < t ∧ (projLineComponentSetting zeroSystem zero_hII).M.atlas.Smooth
        ((projLineComponentSetting zeroSystem zero_hII).S.regWeight t) ∧
      (∀ k : Fin (projLineComponentSetting zeroSystem zero_hII).S.R.N, ∀ x ∈ (projLineComponentSetting zeroSystem zero_hII).S.R.mid k,
        ∀ w : Fin (lineData zeroSystem zero_hII).n → ℂ,
        -δ * ‖w‖ ^ 2 ≤ levi ((projLineComponentSetting zeroSystem zero_hII).S.R.chartFun
          ((projLineComponentSetting zeroSystem zero_hII).S.regWeight t) k)
          ((projLineComponentSetting zeroSystem zero_hII).S.R.chart k x) w) ∧
      ((1 : ℕ) : ℝ) * δ ≤ ((1 : ℕ) : ℝ) * c :=
  LowerBoundFree.NbarChartSemipos.hyps_of_setting _ hc
end NbarChartSemipos
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
