-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_comp_eq_zero_6c0d4b32dbc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:32:09.516485+00:00
-- url     : https://prove2.me/submissions/d3a8c4bc-1ccf-4c35-a191-f6918bf39e7c

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution {g : MRing ι} {δ : K → ℕ} (hδ : δ ∉ g.support.image _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension.blockDeg) : comp g δ = 0 := by
  classical
  unfold comp
  refine Finset.sum_eq_zero fun μ hμ => ?_
  exact absurd (Finset.mem_image.mpr ⟨μ, (Finset.mem_filter.mp hμ).1, (Finset.mem_filter.mp hμ).2⟩) hδ
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
