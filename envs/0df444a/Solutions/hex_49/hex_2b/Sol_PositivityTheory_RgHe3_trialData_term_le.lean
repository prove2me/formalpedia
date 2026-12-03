-- Prove2me | solution 1 for PositivityTheory.RgHe3.trialData.term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T22:24:17.756271+00:00
-- url     : https://prove2.me/submissions/71fdfdfe-4c90-4f22-81b7-663c113bba91

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_c5.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_NormDifferenceBounds_TrialOfInputs
import Theorems.hex_dc.hex_13.Thm_PositivityTheory_RgHe3_trialData_norm_sub_sq_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.trialData
namespace PositivityTheory.RgHe3.trialData
theorem _root_.solution {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (I : V →ₗ[ℂ] W) (hI : ∀ z, ‖I z‖ = ‖z‖) (P : V →ₗ[ℂ] V) (Q : W →ₗ[ℂ] W)
    (hPQ : ∀ z, I (P z) = Q (I z)) (c : ℂ) (η w : V) :
    ‖Q (I (η - w)) - c • I (η - w)‖ ^ 2 ≤ 2 * ‖P η - c • η‖ ^ 2 + 4 * ‖P w‖ ^ 2 + 4 * (‖c‖ ^ 2 * ‖w‖ ^ 2) := by
  have e1 : Q (I (η - w)) - c • I (η - w) = I ((P η - c • η) - (P w - c • w)) := by
    rw [← hPQ, ← map_smul, ← map_sub]
    congr 1
    rw [map_sub, smul_sub]
    abel
  rw [e1, hI]
  have h1 := norm_sub_sq_le (P η - c • η) (P w - c • w)
  have h2 := norm_sub_sq_le (P w) (c • w)
  rw [norm_smul, mul_pow] at h2
  linarith
end PositivityTheory.RgHe3.trialData
