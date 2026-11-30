-- Prove2me | solution 1 for Nikodym.Params.Q_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:51:23.408051+00:00
-- url     : https://prove2.me/submissions/4abb5d2e-80ae-4a47-ba4d-3de5a95d199b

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
theorem _root_.solution (hq : 1 ≤ q) (i : ℕ) : 1 ≤ Q n q i := by
  rw [Q, Nat.one_le_floor_iff]
  exact one_le_rpow (Nat.one_le_cast.2 hq) (div_nonneg zero_le_one (by positivity))
end Nikodym.Params
