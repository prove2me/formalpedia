-- Prove2me | solution 1 for Nikodym.Params.D_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:54:46.824954+00:00
-- url     : https://prove2.me/submissions/e66bb998-e939-4d5d-a539-81acd452279b

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution : D n q 0 = 1 := by simp [D]
end Nikodym.Params
