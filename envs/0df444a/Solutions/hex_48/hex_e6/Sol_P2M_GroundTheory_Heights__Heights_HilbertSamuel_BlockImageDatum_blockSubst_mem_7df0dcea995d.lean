-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockSubst_mem_7df0dcea995d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:08:57.767169+00:00
-- url     : https://prove2.me/submissions/9d1b3c41-6721-4592-b091-f5fade56e2ee

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_be.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageDatum
import Theorems.hex_03.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_mConeMap_blockSubst_c61d1129812d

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageDatum
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]
variable {r : ℕ} {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ}
  {N : Matrix (ι k₀) (Ix (Fin r)) ℤ} {x : Ix (Fin r) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageDatum
theorem _root_.solution (hB : IsBlockImage y k₀ M N x) {f : MvPolynomial (Ix (Fin r)) ℤ}
    (hf : f ∈ coordIdeal ℤ x) : blockSubst k₀ M f ∈ mCoordIdeal y := by
  refine RingHom.mem_ker.mpr ?_
  have hf' : coneMap ℤ x f = 0 := RingHom.mem_ker.mp hf
  change mConeMap y (blockSubst k₀ M f) = 0
  rw [mConeMap_blockSubst hB, hf', map_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageDatum
