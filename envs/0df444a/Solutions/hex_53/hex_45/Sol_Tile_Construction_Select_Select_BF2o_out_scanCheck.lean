-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF2o.out_scanCheck
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:24:14.993182+00:00
-- url     : https://prove2.me/submissions/a4870032-3984-4f99-be2e-160a9a53fcc7

import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
import Theorems.hex_6c.hex_a6.Thm_Tile_Construction_Select_Select_BF2e_out_scanCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.BF2oOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF2o machine table is the `BF2e` machine table.** -/
theorem tables_agree_e : Data.TablesAgree [] BF2e.data data :=
  Data.TablesAgree.of_eq
    (show BF2e.optTable = BF2o.optTable by simp only [BF2e.optTable, BF2o.optTable])
    (show BF2e.keyTable = BF2o.keyTable by simp only [BF2e.keyTable, BF2o.keyTable])
    (show [BF2e.keyALIGN, BF2e.keyFUP, BF2e.keyPACE, BF2e.keyBterm] =
      [BF2o.keyALIGN, BF2o.keyFUP, BF2o.keyPACE, BF2o.keyBterm] from rfl)

/-- **The OUT symbol check** (the `BF2e` check, transferred). -/
theorem out_scanCheck_proof :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true :=
  tables_agree_e.scanCheckB (Data.all_out_nil _) BF2e.out_scanCheck

end Tile.Construction.Select.Select.BF2o



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF2o in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true :=
  @Tile.Construction.Select.Select.BF2o.out_scanCheck_proof
end
