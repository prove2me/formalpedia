-- Prove2me | solution 1 for Tile.Construction.Family.OwnedFamGroupB.race55_sep_odd
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:50:46.273789+00:00
-- url     : https://prove2.me/submissions/64447103-4717-4596-b022-2c591bfc1882

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OwnedFamGroupB
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

end Seed

section Stitch

open Tile.Construction.Prefix.Stitch

end Stitch

theorem race55_sep_odd_proof : ∀ p ∈ race55Stems, Sep p HOdd := by decide

end Tile.Construction.Family.OwnedFamGroupB



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.Seed in
open Tile.Construction.Prefix.Stitch in
theorem solution :
    ∀ p ∈ race55Stems, Sep p HOdd :=
  @Tile.Construction.Family.OwnedFamGroupB.race55_sep_odd_proof
end
