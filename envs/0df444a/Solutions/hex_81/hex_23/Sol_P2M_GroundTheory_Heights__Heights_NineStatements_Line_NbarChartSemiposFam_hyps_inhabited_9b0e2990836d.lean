-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_Line_NbarChartSemiposFam_hyps_inhabited_9b0e2990836d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:40:28.220096+00:00
-- url     : https://prove2.me/submissions/bc5a5945-b020-4b79-abec-8ec368536f82

import Mathlib
import Definitions.hex_17.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StStokesLimitFam
import Definitions.hex_d0.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarChartSemipos
import Definitions.hex_4e.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarChartSemiposFam
import Theorems.hex_5b.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarChartSemiposFam_hyps_of_setting_a304090a0e1f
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E}
open GroundTheory.Heights₂.Heights.NineStatements.Line
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.NineStatements.Line
namespace NbarChartSemiposFam
theorem _root_.solution {c : ℝ} (hc : 0 < c) :
    ∃ t δ : ℝ, 0 < t ∧ (projLineFamilySetting II hII).M.atlas.Smooth ((projLineFamilySetting II hII).S.regWeight t) ∧
      (∀ k : Fin (projLineFamilySetting II hII).S.R.N, ∀ x ∈ (projLineFamilySetting II hII).S.R.mid k,
        ∀ w : Fin (LowerBoundFree.Line.lineData II hII).n → ℂ,
        -δ * ‖w‖ ^ 2 ≤ levi ((projLineFamilySetting II hII).S.R.chartFun ((projLineFamilySetting II hII).S.regWeight t) k)
          ((projLineFamilySetting II hII).S.R.chart k x) w) ∧
      ((1 : ℕ) : ℝ) * δ ≤ ((1 : ℕ) : ℝ) * c :=
  NbarChartSemiposFam.hyps_of_setting _ hc
end NbarChartSemiposFam
end GroundTheory.Heights₂.Heights.NineStatements.Line
