-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.HaarDom.lint_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:13:50.408324+00:00
-- url     : https://prove2.me/submissions/a8f3efa2-d47a-4448-850f-c55fc0956b61

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_77.hex_83.Def_GroundTheory_AutomorphicForms_RealGroupsHaar
import Definitions.hex_c4.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparison
import Theorems.hex_45.hex_13.Thm_GlobalTheory_CompanionTheory_SobGL_HaarDom_map_aH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.HaarDom
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped GroundTheory.Automorphic ENNReal
namespace GlobalTheory.CompanionTheory.SobGL.HaarDom
theorem _root_.solution {n : ℕ} (g : Mat n → ℝ≥0∞) (Q : Set (Idx n → ℝ)) :
    ∫⁻ t in Q, g (1 + cm t) = ∫⁻ x in aH n '' Q, g x ∂(mu0 n) := by
  have hemb := (aH n).measurableEmbedding
  rw [← map_aH, hemb.restrict_map, hemb.lintegral_map,
    Set.preimage_image_eq _ (aH n).injective]
  rfl
end GlobalTheory.CompanionTheory.SobGL.HaarDom
