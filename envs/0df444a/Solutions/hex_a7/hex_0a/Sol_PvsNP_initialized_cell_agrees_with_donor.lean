-- Prove2me | solution 1 for PvsNP.initialized_cell_agrees_with_donor
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:30:08.80108+00:00
-- url     : https://prove2.me/submissions/b8f1fc9e-2f28-4d8d-b808-8b4e24f3a3ca

import Mathlib.Data.Set.Basic

set_option autoImplicit false

theorem solution {Label Tile Cell Value Symbol : Type*}
    (labelTile : Label → Tile) (cellTile : Cell → Tile)
    (support : Cell → Set Label) (initialContent : Cell → (Label → Value) → Symbol)
    (source : Label → Value) (donor : Tile → Label → Value)
    (depends : ∀ (cell : Cell) {left right : Label → Value},
      (∀ label ∈ support cell, left label = right label) →
        initialContent cell left = initialContent cell right)
    (ownerAgrees : ∀ (cell : Cell) (label : Label), label ∈ support cell →
      labelTile label ≠ cellTile cell → donor (labelTile label) label = source label)
    (readerAgrees : ∀ (cell : Cell) (label : Label), label ∈ support cell →
      labelTile label ≠ cellTile cell → donor (cellTile cell) label = source label)
    (cell : Cell) :
    initialContent cell (fun label => donor (labelTile label) label) =
      initialContent cell (donor (cellTile cell)) := by
  apply depends cell
  intro label member
  by_cases sameTile : labelTile label = cellTile cell
  · rw [sameTile]
  · exact (ownerAgrees cell label member sameTile).trans
      (readerAgrees cell label member sameTile).symm
