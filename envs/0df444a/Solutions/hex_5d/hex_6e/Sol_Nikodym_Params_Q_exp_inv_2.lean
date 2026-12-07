-- Prove2me | solution 2 for Nikodym.Params.Q_exp_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:55.035315+00:00
-- url     : https://prove2.me/submissions/b9b92d66-5a67-4ef3-ac20-c0bb16116b09

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
theorem solution (n i : ℕ) :
    1 / ((n : ℝ) * 2 ^ i) = ((n * 2 ^ i : ℕ) : ℝ)⁻¹ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
