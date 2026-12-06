-- Prove2me | solution 1 for Tile.Construction.Platform.Construction.seed_represented
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:18:31.655851+00:00
-- url     : https://prove2.me/submissions/e9685f39-d7cd-4e9a-a810-5741fdbf0703

import Definitions.hex_7c.hex_e2.Def_Tile_Construction_Platform_Construction
import Theorems.hex_1f.hex_aa.Thm_Tile_Construction_Seed_CodeBuilderSeedFields_seedFields_of_emitted

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Native.SeedFields
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedFields

open Tile.ATAM Tile.Geometry Tile.Simulation

/-- The semantic source-centre decoder names the same entry extracted by the
canonical singleton input. This is the naming premise of the emitted-seed
census, with no independent decoder-installation assumption. -/
theorem seed_names_input (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    (Tile.Construction.Native.StringDecodeTables.nativeDecodeTables code hcode hseed).seedOf
        (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
            Tile.Construction.Seed.Inventory.runtimeLabel) =
      some (code.tileOfId (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
          hseed).entry.2) := by
  simp only [Tile.Construction.Native.StringDecodeTables.nativeDecodeTables]
  rw [Tile.Construction.Native.CommonSeedSourceDecoder.seedCTile_runtimeLabel_eq_sourceCentre,
    Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf_centre]
  have hs := (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).seed_eq
  congr 2
  simp [hs]

end Tile.Construction.Native.SeedFields



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

/-- The exact new constructor supplies only the proved emitted-seed fields. -/
theorem seed_fields :
    (representation code hcode hseed scalePred decoder).represented
        Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed scalePred decoder).seed = (code.system hcode).seed ∧
    (representation code hcode hseed scalePred decoder).AnchorDecoded
        Tile.Construction.Encoding.GridLayout.slice
        (codeData code hcode hseed scalePred decoder).anchor
        (simulator code hcode hseed scalePred decoder).seed ∧
    System.StatewiseHolds (simulator code hcode hseed scalePred decoder)
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        (representation code hcode hseed scalePred decoder)
            Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed scalePred decoder))
      (simulator code hcode hseed scalePred decoder).seedState := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  let D := codeData code hcode hseed scalePred decoder
  have hcenter : ∀ i, ((D.center i : Fin D.scale) : Nat) =
      ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : Nat) := by intro i; rfl
  have hprog : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n
      (input.entry.1.decode 2)
      (input.mask hcode) (input.words hcode)
      (r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n (input.entry.1.decode 2)
        (input.mask hcode) (input.words hcode) Tile.Construction.Seed.MacroSeedProgram.centreRel)
      (r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n (input.entry.1.decode 2)
        (input.mask hcode) (input.words hcode)) := by
    simp only [D, input, codeData, Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed,
      Tile.Construction.Model.CodeBuilderTables.R5DecodeTables.toCodeData,
          Tile.Construction.Seed.CodeBuilderGeometry.ofCanonicalGeometry,
      Tile.Construction.Seed.CodeBuilderSeed.codeSeedProgram, r5ValidProgram,
          Tile.Construction.Seed.MacroSeedProgram.r5Program,
      Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin]
  have hseedC : D.seedOf (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
      Tile.Construction.Seed.Inventory.runtimeLabel) =
      some (code.tileOfId input.entry.2) :=
    Tile.Construction.Native.SeedFields.seed_names_input code hcode hseed
  exact Tile.Construction.Seed.CodeBuilderSeedFields.seedFields_of_emitted D input.seed_eq
      Tile.Construction.Seed.Inventory.runtimeLabel
    (input.mask hcode) (input.words hcode) (input.words_length hcode)
    (Tile.Construction.Seed.Seed.centre_stock (input.mask hcode)) hcenter hprog hseedC

theorem seed_represented_proof :
    (representation code hcode hseed scalePred decoder).represented
        Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed scalePred decoder).seed = (code.system hcode).seed :=
  (seed_fields code hcode hseed scalePred decoder).1

end Tile.Construction.Platform.Construction



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Platform in
open Tile.Construction.Platform.Construction in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace (PhysicalTile) in
open Tile.Construction.Model.Witness in
open Tile.Construction.Native.CommitDecoder in
open Tile.Construction.Seed.MacroSeedValid in
theorem solution :
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat)),
    (representation code hcode hseed scalePred decoder).represented
        Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed scalePred decoder).seed = (code.system hcode).seed :=
  @Tile.Construction.Platform.Construction.seed_represented_proof
end
