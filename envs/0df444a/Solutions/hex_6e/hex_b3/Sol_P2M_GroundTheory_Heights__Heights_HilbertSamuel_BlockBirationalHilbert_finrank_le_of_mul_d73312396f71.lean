-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_finrank_le_of_mul_d73312396f71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:12:34.149152+00:00
-- url     : https://prove2.me/submissions/6625d5b3-9713-4b9e-b4fb-80ab314ad661

import Mathlib
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_90.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbFnValueSpan
import Definitions.hex_a9.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHeightsirationalHilb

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockBirationalHilbert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [Fintype K] [∀ k, Fintype (ι k)] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockBirationalHilbert
theorem _root_.solution [CharZero Ω] {V W : Submodule ℚ Ω} [FiniteDimensional ℚ W] {t : Ω} (ht : t ≠ 0)
    (h : V ≤ W.comap (LinearMap.mulLeft ℚ t)) : Module.finrank ℚ V ≤ Module.finrank ℚ W := by
  have hinj : Function.Injective (LinearMap.mulLeft ℚ t) := fun a b hab => mul_left_cancel₀ ht hab
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj V)]
  exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr h)
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockBirationalHilbert
