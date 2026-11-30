-- Prove2me | solution 1 for SPQPoly.claim_3_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T07:35:55.777149+00:00
-- url     : https://prove2.me/submissions/41bd823d-67f2-4086-aa7a-ec64dbc11361

import Definitions.hex_02.hex_12.Def_SPQPoly_p32

open MvPolynomial Filter SPQPoly

-- The two one-variable parts and the remainder from the proof of Claim (3.2.1).
private theorem lower_bound (x : Fin 2 → ℝ) :
    x 0 ^ 2 + x 1 ^ 2 - 2527 ≤ eval x p32 := by
  have first (a : ℝ) :
      a ^ 2 - 21 ≤ 17 * a ^ 6 - 20 * a ^ 4 + 6 * a ^ 2 + 18 * a := by
    nlinarith only [sq_nonneg (a ^ 3), sq_nonneg (a ^ 3 - a),
      sq_nonneg (a ^ 2 - 1), sq_nonneg (a + 1), sq_nonneg a]
  have second (b : ℝ) :
      b ^ 2 - 6 ≤ 17 * b ^ 4 - 19 * b ^ 2 - 19 * b + 21 := by
    nlinarith only [sq_nonneg (b ^ 2 - 1), sq_nonneg (b - 1), sq_nonneg b]
  have remainder (a b : ℝ) : -2500 ≤ a ^ 2 - 20 * a * b + b ^ 4 := by
    nlinarith only [sq_nonneg (a - 10 * b), sq_nonneg (b ^ 2 - 50)]
  simp only [p32, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
  linarith only [first (x 0), second (x 1), remainder (x 0) (x 1)]

theorem solution :
    Tendsto (fun x : Fin 2 → ℝ => eval x p32) (cocompact (Fin 2 → ℝ)) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := Fin 2 → ℝ)).eventually_ge_atTop
    (B + 2528)] with x hx
  have coord (t : ℝ) : |t| ≤ t ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (t - 1/2), sq_nonneg (t + 1/2)]
  have hnorm : ‖x‖ ≤ x 0 ^ 2 + x 1 ^ 2 + 1 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    fin_cases i
    · change |x 0| ≤ _
      linarith only [coord (x 0), sq_nonneg (x 1)]
    · change |x 1| ≤ _
      linarith only [coord (x 1), sq_nonneg (x 0)]
  linarith only [hx, hnorm, lower_bound x]
