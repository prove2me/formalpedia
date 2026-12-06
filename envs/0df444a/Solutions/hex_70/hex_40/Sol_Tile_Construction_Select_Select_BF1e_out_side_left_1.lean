-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF1e.out_side_left_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-24T23:24:07.130141+00:00
-- url     : https://prove2.me/submissions/cb67f91e-0b1b-44ae-ac05-bfd1451e22ab

import Definitions.hex_46.hex_78.Def_Tile_Construction_Select_BF0eOut_grp
import Definitions.hex_54.hex_6e.Def_Tile_Construction_Select_BF1eInstance
import Definitions.hex_4f.hex_6d.Def_Tile_Construction_Select_BF1eOut
import Definitions.hex_2d.hex_fa.Def_Tile_Construction_Select_OutSide
set_option autoImplicit false
set_option relaxedAutoImplicit false


set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem out_side_left_1_proof :
    ((((outCodeOf outCode).take 256).drop (1 * 128)).take 128).all (fun x => if x.1.2.1 = 2 then
      decide (x.1.2.2.dig < 4) && decide (lookupCode (outCodeOf BF.outCode) (outRelabel (1 : Fin 4) x.1) = some x.2) &&
        !diffStates.contains x.2
    else data.rowCheckB (gstep (outStepN (1 : Fin 4))) (admG outAdm) outAlphabet (outCodeOf outCode) x &&
      data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) [x]) = true := by
  decide +kernel

end BF1e

end Select

end Select

end Construction

end Tile

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF1e in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    ((((outCodeOf outCode).take 256).drop (1 * 128)).take 128).all (fun x => if x.1.2.1 = 2 then
      decide (x.1.2.2.dig < 4) && decide (lookupCode (outCodeOf BF.outCode) (outRelabel (1 : Fin 4) x.1) = some x.2) &&
        !diffStates.contains x.2
    else data.rowCheckB (gstep (outStepN (1 : Fin 4))) (admG outAdm) outAlphabet (outCodeOf outCode) x &&
      data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) [x]) = true :=
  @Tile.Construction.Select.Select.BF1e.out_side_left_1_proof
end
