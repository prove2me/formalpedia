-- Prove2me | solution 2 for FriedCrossing.ClusterMatrix.charpoly_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:09.087487+00:00
-- url     : https://prove2.me/submissions/c0c0a65a-b5a5-4468-8fac-4d2e8df993c5

import Definitions.hex_d0.hex_fb.Def_B1s_fried_crossing_purezeros_9_08
import Definitions.hex_ab.hex_37.Def_B1s_fried_cluster_matrices_9_10
set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology Matrix Polynomial
open FriedCrossing.ClusterMatrix
theorem solution (A : Matrix (Fin 4) (Fin 4) ℝ) : A.charpoly.natDegree = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
