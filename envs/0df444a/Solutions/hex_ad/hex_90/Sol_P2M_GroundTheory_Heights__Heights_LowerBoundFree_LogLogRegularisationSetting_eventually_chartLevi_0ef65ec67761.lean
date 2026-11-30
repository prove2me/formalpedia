-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_eventually_chartLevi_0ef65ec67761
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:49:18.958572+00:00
-- url     : https://prove2.me/submissions/35e1c9a8-22fd-4ed5-b4a7-f5724c37061c

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_39.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLevi
import Theorems.hex_ce.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_eventually_closedBall_subset_06fd82d98c11
import Theorems.hex_27.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Regular_CutoffsExist_full_b72b8c5abd7e
import Theorems.hex_7a.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_full_df930b4dcf3b
import Theorems.hex_7c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Regular_KernelPositive_full_d0178664207b
import Theorems.hex_d1.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Regular_MollifiedLowerBound_full_c3e604badf01
import Theorems.hex_29.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxOscillation_full_d24d8bc940bf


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
open Filter Topology Metric ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)} {A : HermLine ι}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace LogLogRegularisationSetting
theorem _root_.solution (S : LogLogRegularisationSetting M Xo A) (hS : S.IsTied) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), M.atlas.Smooth (S.regWeight t) ∧
      ∀ k : Fin S.R.N, ∀ x ∈ S.R.mid k, ∀ w : Fin d → ℂ,
        -(4 * S.Cη * S.e1 t) * ‖w‖ ^ 2 ≤
          levi (S.R.chartFun (S.regWeight t) k) (S.R.chart k x) w := by
  filter_upwards [self_mem_nhdsWithin, S.eventually_closedBall_subset, hS.compare] with t ht hball hcmp
  have hε : 0 < S.e1 t := lt_of_lt_of_le ht (S.e1_ge t ht)
  exact GroundTheory.Heights₂.Heights.Regular.GlueRegularised.full M.Xc d M.atlas S.R S.ρ S.η S.Cη (S.K t) t (S.e1 t)
    S.cutoff ht hε hball hcmp
end LogLogRegularisationSetting
end GroundTheory.Heights₂.Heights.LowerBoundFree
