-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_coe_aeval_chartCoord_fb154be742e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:22:02.916721+00:00
-- url     : https://prove2.me/submissions/27f439d6-a6d0-4823-9c39-4b7afcae2d5e

import Mathlib
import Definitions.hex_52.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartConstantsDetermined
import Definitions.hex_01.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartConstantsDetermined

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry NumberField
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartConstantsDetermined
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (F : Type) [Field F] [NumberField F] [Algebra F Ω]
variable {F}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartConstantsDetermined
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (f : MRing ι) :
    ((aeval (chartCoord F y c) f : ↥(chartRingZ y c ⊔ intsIn F Ω)) : Ω) =
      aeval (fun p => y p / y ⟨p.1, c p.1⟩) f := by
  show (Subalgebra.val _) (aeval (chartCoord F y c) f) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartConstantsDetermined
