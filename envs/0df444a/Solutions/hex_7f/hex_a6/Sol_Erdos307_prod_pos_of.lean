-- Prove2me | solution 1 for Erdos307.prod_pos_of
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:17.410234+00:00
-- url     : https://prove2.me/submissions/b16a0097-e02d-419c-ac53-a84a140601cf

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

open Erdos307
open Finset
theorem solution {S : Finset ℕ} (hS : ∀ s ∈ S, 0 < s) : 0 < ∏ t ∈ S, t :=
  prod_pos hS
