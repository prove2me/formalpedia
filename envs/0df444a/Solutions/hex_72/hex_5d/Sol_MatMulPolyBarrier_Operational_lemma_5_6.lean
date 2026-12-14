-- Prove2me | solution 1 for MatMulPolyBarrier.Operational.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:42:39.673495+00:00
-- url     : https://prove2.me/submissions/af1358fb-8393-47ef-b2de-80512f718e3d

import Mathlib
import Definitions.hex_48.hex_55.Def_MatMulPolyBarrier_Operational_FExpr
import Definitions.hex_5b.hex_e5.Def_MatMulPolyBarrier_Operational_Fstar

set_option autoImplicit false

open MatMulPolyBarrier MatMulPolyBarrier.Operational

/-- Lemma 5.6, p. 39: let `a ≥ b ≥ c ≥ 0` be reals with `c(a + b) > ab`, and
`θ₁ := 1 − 2ab/(ab + bc + ca)`, `θ₂ := 1 − 2bc/(ab + bc + ca)`, `θ₃ := 1 − 2ac/(ab + bc + ca)`.
Then `θ ∈ Θ` and
`aθ₂/((1 − θ₁)(1 − θ₃)) + bθ₃/((1 − θ₁)(1 − θ₂)) + cθ₁/((1 − θ₂)(1 − θ₃)) = (ab + bc + ca)²/(4abc)`. -/
theorem solution (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (h : a * b < c * (a + b)) (θ : Fin 3 → ℝ)
    (hθ₁ : θ 0 = 1 - 2 * a * b / (a * b + b * c + c * a))
    (hθ₂ : θ 1 = 1 - 2 * b * c / (a * b + b * c + c * a))
    (hθ₃ : θ 2 = 1 - 2 * a * c / (a * b + b * c + c * a)) :
    InTheta θ ∧
      a * θ 1 / ((1 - θ 0) * (1 - θ 2)) + b * θ 2 / ((1 - θ 0) * (1 - θ 1)) +
          c * θ 0 / ((1 - θ 1) * (1 - θ 2)) =
        (a * b + b * c + c * a) ^ 2 / (4 * a * b * c) := by
  have hc0 : 0 < c := by
    by_contra hcn
    have hc' : c = 0 := le_antisymm (not_lt.mp hcn) hc
    rw [hc'] at h
    have := mul_nonneg (hc.trans (hbc.trans hab)) (hc.trans hbc)
    linarith
  have hb0 : 0 < b := lt_of_lt_of_le hc0 hbc
  have ha0 : 0 < a := lt_of_lt_of_le hb0 hab
  have hS : 0 < a * b + b * c + c * a := by positivity
  have hS' := hS.ne'
  have e0 : 1 - θ 0 = 2 * a * b / (a * b + b * c + c * a) := by rw [hθ₁]; ring
  have e1 : 1 - θ 1 = 2 * b * c / (a * b + b * c + c * a) := by rw [hθ₂]; ring
  have e2 : 1 - θ 2 = 2 * a * c / (a * b + b * c + c * a) := by rw [hθ₃]; ring
  have p0 : 2 * a * b / (a * b + b * c + c * a) < 1 := by
    rw [div_lt_one hS]; nlinarith
  have p1 : 2 * b * c / (a * b + b * c + c * a) < 1 := by
    rw [div_lt_one hS]
    nlinarith [mul_le_mul_of_nonneg_left (hbc.trans hab) hb0.le, mul_pos hc0 ha0]
  have p2 : 2 * a * c / (a * b + b * c + c * a) < 1 := by
    rw [div_lt_one hS]
    nlinarith [mul_le_mul_of_nonneg_left hbc ha0.le, mul_pos hb0 hc0]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s
    fin_cases s
    · show 0 < θ 0
      linarith
    · show 0 < θ 1
      linarith
    · show 0 < θ 2
      linarith
  · rw [hθ₁, hθ₂, hθ₃]
    field_simp
    ring
  · rw [e0, e1, e2, hθ₁, hθ₂, hθ₃]
    field_simp
    ring
