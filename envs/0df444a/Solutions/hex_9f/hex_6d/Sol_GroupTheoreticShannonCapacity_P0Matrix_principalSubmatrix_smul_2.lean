-- Prove2me | solution 2 for GroupTheoreticShannonCapacity.P0Matrix.principalSubmatrix_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:13.390085+00:00
-- url     : https://prove2.me/submissions/ab3d7bd6-be01-4ca7-8382-d500f8dfc489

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
