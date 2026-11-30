-- Prove2me | solution 1 for Komlos.cast_gridM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:37:34.649673+00:00
-- url     : https://prove2.me/submissions/517e9af6-8985-4266-b2cd-79fe13f623ae

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (N : ℕ) : (gridM N : ℝ) = 6 * N := by
  rw [gridM, Nat.cast_mul, Nat.cast_ofNat]
end Komlos
