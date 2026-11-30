-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_muLine_scaled_h_1caa62f2e938
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:14:58.578792+00:00
-- url     : https://prove2.me/submissions/2a005704-ac00-4a70-a210-bd00960015cf

import Mathlib
import Definitions.hex_32.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_StatementsMuMetric
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_b7.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitDegree
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Definitions.hex_d2.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample
import Theorems.hex_a8.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_eq_smul_orbitRep_d4893c86613a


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo Line
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution (hMu : MuMetricLine.Statement) (II : IntersectionSystem)
    (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
    (c : ℝ) (hc : 0 < c) (z : (Σ _ : Unit, Fin 2) → ℂ) (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    (muLine (lineHodgeScaled II hII c hc)).h z = Real.sqrt c := by
  obtain ⟨a, ha, hza⟩ := exists_eq_smul_orbitRep z
  have hw : ∀ k, ∃ i, orbitRep z ⟨k, i⟩ ≠ 0 := by
    intro k
    obtain ⟨i, hi⟩ := hz k
    refine ⟨i, fun h0 ↦ hi ?_⟩
    rw [hza]
    simp [torusSmul, h0]
  show refNorm 0 z * Real.exp (Real.log (muMetric (lineHodgeScaled II hII c hc) (orbitRep z) /
    refNorm 0 (orbitRep z))) = Real.sqrt c
  rw [hMu II hII c hc _ hw]
  simp only [refNorm, Pi.zero_apply, Int.cast_zero, zero_div, Real.rpow_zero, Finset.prod_const_one,
    div_one, one_mul]
  exact Real.exp_log (Real.sqrt_pos.mpr hc)
end GroundTheory.Heights₂.Heights.LowerBoundFree
