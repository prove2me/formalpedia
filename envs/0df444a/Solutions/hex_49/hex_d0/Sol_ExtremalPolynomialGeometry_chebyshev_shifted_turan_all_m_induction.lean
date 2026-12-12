-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebyshev_shifted_turan_all_m_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:42:35.509886+00:00
-- url     : https://prove2.me/submissions/1908d4b5-3d97-4d16-80ad-147abaf266d5

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_d1.hex_a2.Thm_ExtremalPolynomialGeometry_cheb_add
import Theorems.hex_ec.hex_83.Thm_ExtremalPolynomialGeometry_cheb_pell

open ExtremalPolynomialGeometry

theorem solution (n m : Nat) (x : Int) :
    chebT (n + m) x ^ 2 - chebT n x * chebT (n + 2 * m) x = (1 - x ^ 2) * chebU0 m x ^ 2 ∧
    chebU0 (n + m) x ^ 2 - chebU0 n x * chebU0 (n + 2 * m) x = chebU0 m x ^ 2 := by
  have h1 := cheb_add x n m
  have h2 := cheb_add x (n + m) m
  have hidx : n + 2 * m = (n + m) + m := by omega
  have hp_n := cheb_pell x n
  have hp_m := cheb_pell x m
  rw [hidx, h2.1, h2.2, h1.1, h1.2]
  constructor <;> grind
