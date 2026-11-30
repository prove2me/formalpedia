-- Prove2me | solution 1 for Auto.aux_reductionBracket_positive_slots_u1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:49:13.106134+00:00
-- url     : https://prove2.me/submissions/0c3cbd78-43ab-4b2a-af51-1ec0395c8fcb

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_0f.hex_b8.Thm_Auto_aux_reduction_W_one_coordinates
public import Theorems.hex_9e.hex_ca.Thm_Auto_aux_reductionBracketTerm_nonneg
public import Theorems.hex_2a.hex_be.Thm_Auto_aux_reductionBracket_two_le_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ)
    (hh : h ≠ 0) (hu : q.orientation = 1) :
    scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketLambda D h j)
        (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
    scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketLambda D h j)
        (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) ≤
      ∑ slot : Fin 8,
        aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1) := by
  let f : Fin 8 → ℝ := fun slot =>
    aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1)
  have h2 : 0 ≤ f 2 := by
    dsimp [f]
    exact aux_reductionBracketTerm_nonneg D h (q, 2) j (w0 - w1, w0 + w1)
  have h3 : 0 ≤ f 3 := by
    dsimp [f]
    exact aux_reductionBracketTerm_nonneg D h (q, 3) j (w0 - w1, w0 + w1)
  have h4 : 0 ≤ f 4 := by
    dsimp [f]
    exact aux_reductionBracketTerm_nonneg D h (q, 4) j (w0 - w1, w0 + w1)
  have h5 : 0 ≤ f 5 := by
    dsimp [f]
    exact aux_reductionBracketTerm_nonneg D h (q, 5) j (w0 - w1, w0 + w1)
  have h6 : 0 ≤ f 6 := by
    dsimp [f]
    exact aux_reductionBracketTerm_nonneg D h (q, 6) j (w0 - w1, w0 + w1)
  have h7 : 0 ≤ f 7 := by
    dsimp [f]
    exact aux_reductionBracketTerm_nonneg D h (q, 7) j (w0 - w1, w0 + w1)
  have hactive := aux_reductionBracket_two_le_sum f h2 h3 h4 h5 h6 h7
  simpa [f, aux_reductionBracketTerm, aux_reductionBracketScales,
    aux_reductionBracketOrientation, hh, hu,
    aux_reduction_W_one_coordinates] using hactive
end Auto
