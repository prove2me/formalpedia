-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_InLat_mul_82b708e9c7f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:22:19.041361+00:00
-- url     : https://prove2.me/submissions/0f268f7c-a274-4bc4-b418-48c92cac5905

import Mathlib
import Definitions.hex_62.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerHeightsirational
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_88.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNefGeneric
import Definitions.hex_01.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerHeightsirational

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerHeightsirational
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerHeightsirational
namespace InLat
theorem _root_.solution {y : (Σ k, ι k) → Ω} {α β : K → ℤ} {x x' : Ω} (hx : InLat y α x) (hx' : InLat y β x') :
    InLat y (α + β) (x * x') := by
  intro c hc
  have hp : ∏ k, y ⟨k, c k⟩ ^ (-((α + β) k)) =
      (∏ k, y ⟨k, c k⟩ ^ (-(α k))) * ∏ k, y ⟨k, c k⟩ ^ (-(β k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Pi.add_apply, neg_add, zpow_add₀ (hc k)]
  have h : x * x' * ∏ k, y ⟨k, c k⟩ ^ (-((α + β) k)) =
      (x * ∏ k, y ⟨k, c k⟩ ^ (-(α k))) * (x' * ∏ k, y ⟨k, c k⟩ ^ (-(β k))) := by
    rw [hp]; ring
  rw [h]
  exact Subalgebra.mul_mem _ (hx c hc) (hx' c hc)
end InLat
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerHeightsirational
