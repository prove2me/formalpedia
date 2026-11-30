-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_resPt_mem_16bd03999d28
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:29:12.004036+00:00
-- url     : https://prove2.me/submissions/ecabc519-2174-455e-bc17-d07d98b7ab80

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous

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
open scoped ComplexConjugate ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
theorem _root_.solution {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] (d : HSMDatum D Ω κ)
    (y : d.R.X) : ∀ h ∈ coordIdeal ℤ d.x, eval (resPt d y) (map (Int.castRingHom ℂ) h) = 0 :=
  (d.R.mem y y (d.R.mem_U y)).2
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
