-- Prove2me | solution 1 for Nikodym.Params.M_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:59:09.054718+00:00
-- url     : https://prove2.me/submissions/bcc3d759-e790-4619-bc01-731c47a8e172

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
theorem _root_.solution : (M n q : ℝ) ≤ (q : ℝ) ^ (1 / (n : ℝ)) :=
  Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
end Nikodym.Params
