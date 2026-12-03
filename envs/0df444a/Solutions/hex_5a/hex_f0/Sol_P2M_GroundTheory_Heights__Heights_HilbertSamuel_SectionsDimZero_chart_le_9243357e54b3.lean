-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_chart_le_9243357e54b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T00:04:01.779122+00:00
-- url     : https://prove2.me/submissions/6aeed427-e3ce-4367-9ae7-aba95125c49f

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Theorems.hex_b1.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_rt_mem_871fad5936ff
import Theorems.hex_92.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_inv_mem_chart_90a418ffe9f1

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
theorem _root_.solution {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1) (c c' : ∀ k, ι k)
    (hc' : ∀ k, y ⟨k, c' k⟩ ≠ 0) : chartRingQ y c ≤ chartRingQ y c' := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨p, rfl⟩
  have e : y p / y ⟨p.1, c p.1⟩ = rt y c' p * (y ⟨p.1, c p.1⟩ / y ⟨p.1, c' p.1⟩)⁻¹ := by
    rw [rt, inv_div, div_mul_div_cancel₀ (hc' p.1)]
  show y p / y ⟨p.1, c p.1⟩ ∈ chartRingQ y c'
  rw [e]
  exact mul_mem (rt_mem y c' p) (inv_mem_chart hP c' hc' p.1 (c p.1))
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
