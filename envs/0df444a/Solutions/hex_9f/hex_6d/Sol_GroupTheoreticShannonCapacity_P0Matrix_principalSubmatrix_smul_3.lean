-- Prove2me | solution 3 for GroupTheoreticShannonCapacity.P0Matrix.principalSubmatrix_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:55:05.825394+00:00
-- url     : https://prove2.me/submissions/fee1446f-34fb-4d2a-99be-b6aa210512ab

import Mathlib.Topology.Instances.Matrix
import Definitions.hex_59.hex_90.Def_GroupTheoreticShannonCapacity_Lattice
import Definitions.hex_c2.hex_dd.Def_GroupTheoreticShannonCapacity_Basic
import Definitions.hex_ae.hex_b7.Def_GroupTheoreticShannonCapacity_P0Matrix
set_option autoImplicit true
open GroupTheoreticShannonCapacity GroupTheoreticShannonCapacity.P0Matrix
open Matrix Finset
theorem solution (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (S : Finset (Fin n)) :
    principalSubmatrix n (c • M) S = c • principalSubmatrix n M S := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold principalSubmatrix; first | rfl | omega | ring | norm_num | simp_all | grind)
