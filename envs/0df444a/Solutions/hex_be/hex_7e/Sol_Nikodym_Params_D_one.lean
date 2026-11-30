-- Prove2me | solution 1 for Nikodym.Params.D_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:00:59.617861+00:00
-- url     : https://prove2.me/submissions/2eac7456-5b5c-41f4-892b-4d81190007f1

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_bf.hex_02.Thm_Nikodym_Params_D_zero
attribute [local simp] Nikodym.Params.D_zero

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution : D n q 1 = 1 := by simp [D]
end Nikodym.Params
