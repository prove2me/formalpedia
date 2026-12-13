-- Prove2me | solution 2 for HybridK4BurgersCerts.cert_thm3_k4_dirichlet_coercivity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.947331+00:00
-- url     : https://prove2.me/submissions/49953bd0-0051-46d4-aa54-d85ff50ac12b

import Mathlib
import Definitions.hex_5f.hex_f2.Def_HybridK4BurgersCerts_8GDBJH

open HybridK4BurgersCerts
theorem solution :
    -- 2 - sqrt(2) > 585/1000 <=> sqrt(2) < 1415/1000 <=> 2*10^6 < 1415^2 (2000000 < 2002225)
    -- 2 - sqrt(2) < 586/1000 <=> sqrt(2) > 1414/1000 <=> 1414^2 < 2*10^6 (1999396 < 2000000)
    -- Matrix trace = 2+2+2 = 6; sum of 2x2 principal minors = (4-0)+(4-1)+(4-1) = 10; det = 2*(4-1) - 1*(2) = 4
    (2 + 2 + 2 == 6)
    && (4 + 3 + 3 == 10)
    && (2 * 3 == 4 + 2)
    && Nat.blt 2000000 (1415 * 1415)
    && Nat.blt (1414 * 1414) 2000000 = true := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
