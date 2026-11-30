-- Prove2me | solution 1 for FD1D.V5.Balanced.law_mass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:39:59.33705+00:00
-- url     : https://prove2.me/submissions/6baa684e-3140-4ffc-bae9-6e99bc0ff8e6

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Balanced
theorem _root_.solution (L m : ℕ) (a : ℝ)
    (x : InventoryState (DyadicNode L) m) :
    (law L m a).mass x =
      if x ∈ potentialMaximizers L m a then
        1 / ((potentialMaximizers L m a).card : ℝ)
      else 0 :=
  rfl
end FD1D.V5.Balanced
