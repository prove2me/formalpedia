-- Prove2me | solution 1 for Nikodym.Params.one_le_q_of_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:01:31.600049+00:00
-- url     : https://prove2.me/submissions/c1652049-ccf5-4eca-9eb0-c221aa4bcb8d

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
theorem _root_.solution {h : ℕ} (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) : 1 ≤ q :=
  (Nat.one_le_two_pow).trans hq
end Nikodym.Params
