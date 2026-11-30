-- Prove2me | solution 1 for Nikodym.Params.Q_exp_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:30.963299+00:00
-- url     : https://prove2.me/submissions/69e94d73-a884-4279-afc6-0b4b6df9e1a9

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
theorem _root_.solution (n i : ℕ) :
    1 / ((n : ℝ) * 2 ^ i) = ((n * 2 ^ i : ℕ) : ℝ)⁻¹ := by
  rw [one_div]
  norm_cast
end Nikodym.Params
