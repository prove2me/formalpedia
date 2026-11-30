-- Prove2me | solution 1 for GlobalTheory.SchurOrth.inner_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:25:12.691525+00:00
-- url     : https://prove2.me/submissions/39418af7-bb03-4420-a3ab-40f8111568ba

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_77.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalarStatement
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.SchurOrth
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
omit [CompleteSpace H] [MeasurableSpace G]
namespace GlobalTheory.SchurOrth
theorem _root_.solution (π : G →* (H →L[ℂ] H)) (hπ : ∀ g v, ‖π g v‖ = ‖v‖) (g : G) (a b : H) :
    ⟪a, π g b⟫_ℂ = ⟪π g⁻¹ a, b⟫_ℂ := by
  let e : H →ₗᵢ[ℂ] H := ⟨(π g : H →ₗ[ℂ] H), hπ g⟩
  have h1 := e.inner_map_map (π g⁻¹ a) b
  have h2 : π g (π g⁻¹ a) = a := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  rw [← h1]
  change _ = ⟪π g (π g⁻¹ a), π g b⟫_ℂ
  rw [h2]
end GlobalTheory.SchurOrth
