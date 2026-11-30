-- Prove2me | solution 1 for Kyprianou.Ch05.zeroDriftJumpRepresentationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:35:18.33667+00:00
-- url     : https://prove2.me/submissions/75af481d-1479-4cd1-89ee-70c45c44b3bb

import Mathlib
import Theorems.hex_6d.hex_eb.Thm_Kyprianou_Ch04_bvPathRepV1
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Zero-drift BV pathwise jump representation. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (T : LevyKhintchineTriple)
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp (((t : ℝ) : ℂ) *
          Kyprianou.Ch01.levyTripleExponent T ξ))
    (hBV : T.gaussianVariance = 0 ∧
      (∫⁻ y in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal |y| ∂T.levyMeasure) < ⊤)
    (hd : T.drift -
      ∫ y in Ioo (-1 : ℝ) 1, y ∂T.levyMeasure = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Summable (fun s : Ioc (0 : ℝ≥0) t =>
        |X s ω - leftLim (fun u => X u ω) s|) ∧
      X t ω = ∑' s : Ioc (0 : ℝ≥0) t,
        (X s ω - leftLim (fun u => X u ω) s) := by
  have h := Kyprianou.Ch04.bvPathRepV1 P X hX T hchar hBV 0 hd.symm
  filter_upwards [h] with ω hω
  intro t
  simpa only [zero_mul, zero_add] using hω t

