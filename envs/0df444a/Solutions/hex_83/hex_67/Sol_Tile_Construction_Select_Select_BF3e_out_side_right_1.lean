-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF3e.out_side_right_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:14:42.625739+00:00
-- url     : https://prove2.me/submissions/6bf0b25f-888e-4ca1-902e-6f44f4d6175c

import Definitions.hex_46.hex_78.Def_Tile_Construction_Select_BF0eOut_grp
import Definitions.hex_14.hex_bd.Def_Tile_Construction_Select_BF3eInstance
import Definitions.hex_33.hex_2a.Def_Tile_Construction_Select_BF3eOut
import Definitions.hex_2d.hex_fa.Def_Tile_Construction_Select_OutSide
set_option autoImplicit false
set_option relaxedAutoImplicit false


set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem out_side_right_1_proof :
    ((((outCodeOf BF.outCode).take 256).drop (1 * 128)).take 128).all (fun y => !decide (y.1.2.1 = 2) ||
      (decide (y.1.2.2.dig < 4) && decide (lookupCode (outCodeOf outCode) (outUnlabel (3 : Fin 4) y.1) = some y.2))) = true := by
  decide +kernel

end BF3e

end Select

end Select

end Construction

end Tile

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF3e in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    ((((outCodeOf BF.outCode).take 256).drop (1 * 128)).take 128).all (fun y => !decide (y.1.2.1 = 2) ||
      (decide (y.1.2.2.dig < 4) && decide (lookupCode (outCodeOf outCode) (outUnlabel (3 : Fin 4) y.1) = some y.2))) = true :=
  @Tile.Construction.Select.Select.BF3e.out_side_right_1_proof
end
