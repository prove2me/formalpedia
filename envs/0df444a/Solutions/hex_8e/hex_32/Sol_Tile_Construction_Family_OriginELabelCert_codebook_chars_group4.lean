-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:31:34.170711+00:00
-- url     : https://prove2.me/submissions/e50f3233-3160-4d34-869f-d3ad88049bc1

import Definitions.hex_8c.hex_af.Def_Tile_Construction_Family_OriginELabelCert
import Init.Data.String.Lemmas.StringOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Definitions.hex_ed.hex_99.Def_Tile_Construction_Family_OriginELabelBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OriginELabelCert
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginELabelCert

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

variable {α β : Type}

theorem codebook_chars_raw96 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock96 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock96 := by decide +kernel

theorem codebook_chars_raw97 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock97 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock97 := by decide +kernel

theorem codebook_chars_raw98 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock98 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock98 := by decide +kernel

theorem codebook_chars_raw99 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock99 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock99 := by decide +kernel

theorem codebook_chars_raw100 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock100 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock100 := by decide +kernel

theorem codebook_chars_raw101 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock101 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock101 := by decide +kernel

theorem codebook_chars_raw102 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock102 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock102 := by decide +kernel

theorem codebook_chars_raw103 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock103 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock103 := by decide +kernel

theorem codebook_chars_raw104 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock104 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock104 := by decide +kernel

theorem codebook_chars_raw105 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock105 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock105 := by decide +kernel

theorem codebook_chars_raw106 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock106 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock106 := by decide +kernel

theorem codebook_chars_raw107 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock107 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock107 := by decide +kernel

theorem codebook_chars_raw108 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock108 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock108 := by decide +kernel

theorem codebook_chars_raw109 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock109 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock109 := by decide +kernel

theorem codebook_chars_raw110 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock110 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock110 := by decide +kernel

theorem codebook_chars_raw111 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock111 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock111 := by decide +kernel

theorem codebook_chars_raw112 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock112 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock112 := by decide +kernel

theorem codebook_chars_raw113 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock113 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock113 := by decide +kernel

theorem codebook_chars_raw114 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock114 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock114 := by decide +kernel

theorem codebook_chars_raw115 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock115 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock115 := by decide +kernel

theorem codebook_chars_raw116 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock116 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock116 := by decide +kernel

theorem codebook_chars_raw117 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock117 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock117 := by decide +kernel

theorem codebook_chars_raw118 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock118 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock118 := by decide +kernel

theorem codebook_chars_raw119 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock119 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock119 := by decide +kernel

theorem codebook_chars_group4_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock96 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock96) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock97 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock97) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock98 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock98) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock99 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock99) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock100 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock100) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock101 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock101) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock102 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock102) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock103 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock103) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock104 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock104) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock105 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock105) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock106 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock106) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock107 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock107) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock108 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock108) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock109 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock109) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock110 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock110) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock111 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock111) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock112 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock112) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock113 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock113) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock114 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock114) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock115 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock115) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock116 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock116) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock117 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock117) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock118 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock118) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock119 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock119) :=
  ⟨codebook_chars_raw96, codebook_chars_raw97, codebook_chars_raw98, codebook_chars_raw99, codebook_chars_raw100, codebook_chars_raw101, codebook_chars_raw102, codebook_chars_raw103, codebook_chars_raw104, codebook_chars_raw105, codebook_chars_raw106, codebook_chars_raw107, codebook_chars_raw108, codebook_chars_raw109, codebook_chars_raw110, codebook_chars_raw111, codebook_chars_raw112, codebook_chars_raw113, codebook_chars_raw114, codebook_chars_raw115, codebook_chars_raw116, codebook_chars_raw117, codebook_chars_raw118, codebook_chars_raw119⟩

end Tile.Construction.Family.OriginELabelCert



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OriginELabelCert in
open Lean in
open Elab in
open Command in
open Meta in
open Tile.Checker.IndexTree in
open Tile.Construction.Family.OriginELabelBase (labelAt) in
open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree) in
theorem solution :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock96 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock96) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock97 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock97) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock98 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock98) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock99 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock99) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock100 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock100) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock101 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock101) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock102 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock102) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock103 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock103) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock104 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock104) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock105 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock105) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock106 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock106) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock107 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock107) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock108 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock108) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock109 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock109) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock110 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock110) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock111 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock111) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock112 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock112) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock113 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock113) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock114 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock114) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock115 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock115) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock116 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock116) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock117 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock117) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock118 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock118) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock119 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock119) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group4_proof
end
