-- Prove2me | solution 1 for GlobalTheory.T.admissible_form_eq_mul_point_class_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:29:16.005408+00:00
-- url     : https://prove2.me/submissions/c46fd6eb-2e6a-4b6f-bcd5-606137a4182c

import Mathlib
import Definitions.hex_80.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormEqMulPointClassValue
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_d6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormEqMulPointClassValueStatement
import Theorems.hex_a8.hex_93.Thm_GlobalTheory_GrassTop_span_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (P : MvPolynomial ((E →+* ℂ) × ℕ) ℝ), ∃ β : ℝ, ∀ Θ : MvPolynomial ((E →+* ℂ) × ℕ) ℝ →ₗ[ℝ] ℝ, GlobalTheory.Schubert.admitted H Dw Θ → Θ P = β * Θ (GlobalTheory.LieBase.pointPoly H Dw) := by
  first | exact @GlobalTheory.GrassTop.span_point | exact GlobalTheory.GrassTop.span_point | (intros; apply GlobalTheory.GrassTop.span_point <;> assumption)
end _root_.GlobalTheory.T
