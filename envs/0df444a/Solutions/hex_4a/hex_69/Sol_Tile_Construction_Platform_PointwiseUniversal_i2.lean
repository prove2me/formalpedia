-- Prove2me | solution 1 for Tile.Construction.Platform.PointwiseUniversal.i2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:18:48.631739+00:00
-- url     : https://prove2.me/submissions/d1f12df3-d29a-4179-955e-9606e9e0aa4c

import Theorems.hex_6c.hex_01.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_i2_of_open
import Theorems.hex_29.hex_d9.Thm_Tile_Construction_Orientation_Certificate_orientation

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Platform.PointwiseUniversal
section

set_option autoImplicit false

namespace Tile.Construction.Platform.PointwiseUniversal

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

universe u

theorem i2_proof :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} :=
  Tile.Construction.Platform.PointwiseUniversalReduction.i2_of_open
      ⟨Tile.Construction.Orientation.Certificate.orientation⟩

end Tile.Construction.Platform.PointwiseUniversal



end

section
universe u
open Tile in
open Tile.Construction in
open Tile.Construction.Platform in
open Tile.Construction.Platform.PointwiseUniversal in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
theorem solution :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} :=
  @Tile.Construction.Platform.PointwiseUniversal.i2_proof
end
