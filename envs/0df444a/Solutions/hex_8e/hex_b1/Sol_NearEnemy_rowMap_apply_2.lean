-- Prove2me | solution 2 for NearEnemy.rowMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.453098+00:00
-- url     : https://prove2.me/submissions/e8da516f-2c7e-49c9-a6e1-c91c605314ab

import Mathlib
import Definitions.hex_5b.hex_47.Def_NearEnemyDefs

universe u_1
open scoped RealInnerProductSpace
open scoped Classical
open MvPolynomial
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]
open NearEnemy
theorem solution (r : Fin 2 → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (k : Fin 2) :
    rowMap r x k = ⟪r k, x⟫ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rowMap; first | rfl | simp_all | ring | omega | grind | aesop)
