-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_inv_mem_chart_90a418ffe9f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:58:55.715273+00:00
-- url     : https://prove2.me/submissions/34589ae1-829c-4652-bc6f-b68c07c7b4ad

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Theorems.hex_b1.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_rt_mem_871fad5936ff
import Theorems.hex_af.hex_60.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CoordCurveDegree_isAlgebraic_ratio_a456e2cba585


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
theorem _root_.solution {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (k : K) (i : ι k) :
    (y ⟨k, i⟩ / y ⟨k, c k⟩)⁻¹ ∈ chartRingQ y c :=
  Subalgebra.inv_mem_of_algebraic (A := chartRingQ y c) (x := ⟨_, rt_mem y c ⟨k, i⟩⟩)
    (CoordCurveDegree.isAlgebraic_ratio hP c hc ⟨k, i⟩)
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
