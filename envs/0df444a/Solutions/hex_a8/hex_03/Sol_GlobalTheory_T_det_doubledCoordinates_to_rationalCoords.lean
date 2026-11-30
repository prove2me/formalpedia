-- Prove2me | solution 1 for GlobalTheory.T.det_doubledCoordinates_to_rationalCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:09.609465+00:00
-- url     : https://prove2.me/submissions/8f65f440-e8f6-45da-9dd3-88761b322252

import Mathlib
import Definitions.hex_83.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetDoubledCoordinatesToRationalCoords
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_fc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetDoubledCoordinatesToRationalCoordsStatement
import Theorems.hex_d9.hex_f4.Thm_GlobalTheory_SW_det_dbl_coords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (idx : Fin g ≃ X.Ψ × Fin r) (e : (Fin g ⊕ Fin g) ≃ QI E r), ∃ c : ℂ, ∀ x₁ x₂ : Frame X.Ψ r, ∃ L : Matrix (QI E r) (Fin g ⊕ Fin g) ℂ, (L.submatrix e id).det = c * ∏ τ : X.Ψ, ((aLin X x₁ x₂ τ).det * (aAnti X x₁ x₂ τ).det)⁻¹ ∧ ∀ (n : ℕ) (z₁ w : Fin n → Fin g → ℂ) (k : Fin n), zetaOf X.Ψ (dblz X idx x₁ x₂ z₁ w) (dblz' X idx x₁ x₂ z₁ w) k = L *ᵥ Sum.elim (z₁ k) (w k) := by
  first | exact @GlobalTheory.SW.det_dbl_coords | exact GlobalTheory.SW.det_dbl_coords | (intros; apply GlobalTheory.SW.det_dbl_coords <;> assumption)
end _root_.GlobalTheory.T
