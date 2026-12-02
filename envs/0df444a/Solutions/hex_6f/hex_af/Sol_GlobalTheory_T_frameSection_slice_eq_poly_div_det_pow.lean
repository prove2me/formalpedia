-- Prove2me | solution 1 for GlobalTheory.T.frameSection_slice_eq_poly_div_det_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:10.602174+00:00
-- url     : https://prove2.me/submissions/a402952f-d921-4307-81f7-3a4ba39569c5

import Mathlib
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSectionSliceEqPolyDivDetPow
import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_e8.hex_76.Def_ReciprocityTheory_SemistableReduction_LatAll
import Definitions.hex_2a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSectionSliceEqPolyDivDetPowStatement
import Theorems.hex_ee.hex_6e.Thm_GlobalTheory_section_slice_eq_poly_div_det_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) [DecidableEq X.Ψ], (∀ x : Frame X.Ψ r, x ∈ X.dom ↔ ∀ τ, (mat x τ).det ≠ 0) → ∀ (la : Wt X.Ψ r) (N : ℕ), (∀ τ i, 0 ≤ la τ i + N) → ∀ P : Frame X.Ψ r → ℂ, X.IsSec la P → ∀ x ∈ X.dom, ∀ τ : X.Ψ, ∃ F : MvPolynomial (Fin r × Fin r) ℂ, F.IsHomogeneous (∑ i, (la τ i + N).toNat) ∧ ∀ y : Fin r → Fin r → ℂ, (Matrix.of y).det ≠ 0 → P (Function.update x τ y) = MvPolynomial.eval (fun ij => y ij.1 ij.2) F * ((Matrix.of y).det)⁻¹ ^ N := by
  first | exact @GlobalTheory.section_slice_eq_poly_div_det_pow | exact GlobalTheory.section_slice_eq_poly_div_det_pow | (intros; apply GlobalTheory.section_slice_eq_poly_div_det_pow <;> assumption)
end _root_.GlobalTheory.T
