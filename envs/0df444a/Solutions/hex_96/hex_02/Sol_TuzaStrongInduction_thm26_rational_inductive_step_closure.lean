-- Prove2me | solution 1 for TuzaStrongInduction.thm26_rational_inductive_step_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:41:07.804764+00:00
-- url     : https://prove2.me/submissions/c2355a44-48fc-40eb-91e8-18165e5b7211

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction
import Theorems.hex_8a.hex_14.Thm_TuzaStrongInduction_thm20_master_one_step_contraction
import Theorems.hex_2f.hex_7a.Thm_TuzaStrongInduction_thm24_self_contraction_iff_quadratic

open TuzaStrongInduction in
theorem solution (P : TuzaParams) (p q : Int)
    (hn : 0 ≤ P.n) (hp : 3 * p < 20 * q)
    (hquad : 36 * p * p - 439 * p * q + 945 * q * q ≤ 0)
    (V : ValidSystem P p q) :
    q * P.tau ≤ p * P.n := by
  have hq : 0 < q := V.hq_pos
  have hW_pos : 0 < 16 * (85 * q - 9 * p) := by omega
  have hstep := thm20_master_one_step_contraction P p q hp V
  have hcontr : 36 * (105 * q - 11 * p) * q ≤ 16 * (85 * q - 9 * p) * p := by
    have := thm24_self_contraction_iff_quadratic p q
    omega
  have h1 : 16 * (85 * q - 9 * p) * (q * P.tau) ≤ 36 * (105 * q - 11 * p) * q * P.n := by
    have := Int.mul_le_mul_of_nonneg_left hstep (show 0 ≤ q by omega)
    have eL : q * (16 * (85 * q - 9 * p) * P.tau) = 16 * (85 * q - 9 * p) * (q * P.tau) := by
      calc q * (16 * (85 * q - 9 * p) * P.tau)
          = 16 * (85 * q - 9 * p) * P.tau * q := Int.mul_comm _ _
        _ = 16 * (85 * q - 9 * p) * (P.tau * q) := Int.mul_assoc _ _ _
        _ = 16 * (85 * q - 9 * p) * (q * P.tau) := by rw [Int.mul_comm P.tau q]
    have eR : q * (36 * (105 * q - 11 * p) * P.n) = 36 * (105 * q - 11 * p) * q * P.n := by
      calc q * (36 * (105 * q - 11 * p) * P.n)
          = (q * (36 * (105 * q - 11 * p))) * P.n := (Int.mul_assoc _ _ _).symm
        _ = (36 * (105 * q - 11 * p) * q) * P.n := by rw [Int.mul_comm q]
    omega
  have h2 : 36 * (105 * q - 11 * p) * q * P.n ≤ 16 * (85 * q - 9 * p) * (p * P.n) := by
    have := Int.mul_le_mul_of_nonneg_right hcontr hn
    have eR : 16 * (85 * q - 9 * p) * p * P.n = 16 * (85 * q - 9 * p) * (p * P.n) :=
      Int.mul_assoc _ _ _
    omega
  have h3 : 16 * (85 * q - 9 * p) * (q * P.tau) ≤ 16 * (85 * q - 9 * p) * (p * P.n) :=
    Int.le_trans h1 h2
  -- Cancel strictly positive factor 16*(85*q - 9*p) > 0 constructively (no Classical.choice!)
  have hdiff : 0 ≤ 16 * (85 * q - 9 * p) * (p * P.n - q * P.tau) := by
    rw [Int.mul_sub]; omega
  if hle : q * P.tau ≤ p * P.n then
    exact hle
  else
    exfalso
    have hprod_neg : 16 * (85 * q - 9 * p) * (p * P.n - q * P.tau) < 0 := by
      have hpos_m : 0 < 16 * (85 * q - 9 * p) * (q * P.tau - p * P.n) :=
        Int.mul_pos hW_pos (by omega)
      have heq : 16 * (85 * q - 9 * p) * (p * P.n - q * P.tau)
                 = -(16 * (85 * q - 9 * p) * (q * P.tau - p * P.n)) := by
        rw [← Int.mul_neg]; congr 1; omega
      omega
    omega
