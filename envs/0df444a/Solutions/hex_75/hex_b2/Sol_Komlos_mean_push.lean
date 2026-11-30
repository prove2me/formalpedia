-- Prove2me | solution 1 for Komlos.mean_push
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:35:18.927577+00:00
-- url     : https://prove2.me/submissions/000a22c1-dc47-4348-b0c5-d29d9aaea742

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}
namespace Komlos
theorem _root_.solution [Module ℝ F] (P : E →₀ ℝ) : mean (push e he P) = P.sum fun x r ↦ r • e x := by
  rw [mean, sum_push]
end Komlos
