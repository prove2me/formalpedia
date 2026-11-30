-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwistAlt_ptsIntegral_const_weight_6ec7188dcfba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:31:38.162664+00:00
-- url     : https://prove2.me/submissions/119aae87-8ee6-41ca-a8d9-512248bd2198

import Mathlib
import Definitions.hex_9f.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopConstantTwist
import Definitions.hex_73.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PTelescope
import Definitions.hex_f5.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheetA
import Definitions.hex_75.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTopConstantTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TopConstantTwistAlt
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TopConstantTwistAlt
theorem _root_.solution (P : Ideal (MRing ι)) (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) (c : ℝ) :
    ptsIntegral P φ (fun _ => c) = c * ptsIntegral P φ (fun _ => 1) := by
  unfold ptsIntegral
  split_ifs with hΨ
  · unfold ptsIntegralAt
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [mul_finsum_mem]
    refine finsum_congr fun w => ?_
    congr 1
    funext _
    unfold sheetDensity
    split_ifs <;> ring
  · ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.TopConstantTwistAlt
