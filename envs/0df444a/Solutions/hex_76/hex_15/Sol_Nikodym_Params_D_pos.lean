-- Prove2me | solution 1 for Nikodym.Params.D_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:57:50.638034+00:00
-- url     : https://prove2.me/submissions/308ba73d-723d-4438-8f43-38ba9d2e2a59

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_71.hex_89.Thm_Nikodym_Params_Q_pos

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hq : 1 ≤ q) (i : ℕ) : 1 ≤ D n q i :=
  one_le_prod' fun j _ ↦ Q_pos hq j
end Nikodym.Params
