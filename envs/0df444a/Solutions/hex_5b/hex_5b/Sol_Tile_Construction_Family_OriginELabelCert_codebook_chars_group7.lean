-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:39:04.815017+00:00
-- url     : https://prove2.me/submissions/c96f3856-4958-45a1-9245-99e47b80add2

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

theorem codebook_chars_raw168 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock168 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock168 := by decide +kernel

theorem codebook_chars_raw169 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock169 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock169 := by decide +kernel

theorem codebook_chars_raw170 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock170 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock170 := by decide +kernel

theorem codebook_chars_raw171 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock171 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock171 := by decide +kernel

theorem codebook_chars_raw172 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock172 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock172 := by decide +kernel

theorem codebook_chars_raw173 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock173 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock173 := by decide +kernel

theorem codebook_chars_raw174 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock174 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock174 := by decide +kernel

theorem codebook_chars_raw175 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock175 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock175 := by decide +kernel

theorem codebook_chars_raw176 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock176 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock176 := by decide +kernel

theorem codebook_chars_raw177 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock177 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock177 := by decide +kernel

theorem codebook_chars_raw178 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock178 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock178 := by decide +kernel

theorem codebook_chars_raw179 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock179 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock179 := by decide +kernel

theorem codebook_chars_raw180 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock180 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock180 := by decide +kernel

theorem codebook_chars_raw181 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock181 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock181 := by decide +kernel

theorem codebook_chars_raw182 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock182 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock182 := by decide +kernel

theorem codebook_chars_raw183 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock183 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock183 := by decide +kernel

theorem codebook_chars_raw184 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock184 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock184 := by decide +kernel

theorem codebook_chars_raw185 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock185 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock185 := by decide +kernel

theorem codebook_chars_raw186 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock186 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock186 := by decide +kernel

theorem codebook_chars_raw187 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock187 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock187 := by decide +kernel

theorem codebook_chars_raw188 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock188 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock188 := by decide +kernel

theorem codebook_chars_raw189 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock189 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock189 := by decide +kernel

theorem codebook_chars_raw190 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock190 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock190 := by decide +kernel

theorem codebook_chars_raw191 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock191 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock191 := by decide +kernel

theorem codebook_chars_group7_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock168 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock168) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock169 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock169) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock170 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock170) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock171 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock171) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock172 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock172) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock173 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock173) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock174 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock174) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock175 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock175) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock176 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock176) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock177 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock177) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock178 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock178) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock179 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock179) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock180 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock180) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock181 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock181) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock182 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock182) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock183 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock183) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock184 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock184) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock185 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock185) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock186 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock186) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock187 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock187) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock188 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock188) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock189 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock189) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock190 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock190) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock191 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock191) :=
  ⟨codebook_chars_raw168, codebook_chars_raw169, codebook_chars_raw170, codebook_chars_raw171, codebook_chars_raw172, codebook_chars_raw173, codebook_chars_raw174, codebook_chars_raw175, codebook_chars_raw176, codebook_chars_raw177, codebook_chars_raw178, codebook_chars_raw179, codebook_chars_raw180, codebook_chars_raw181, codebook_chars_raw182, codebook_chars_raw183, codebook_chars_raw184, codebook_chars_raw185, codebook_chars_raw186, codebook_chars_raw187, codebook_chars_raw188, codebook_chars_raw189, codebook_chars_raw190, codebook_chars_raw191⟩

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
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock168 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock168) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock169 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock169) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock170 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock170) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock171 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock171) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock172 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock172) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock173 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock173) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock174 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock174) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock175 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock175) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock176 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock176) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock177 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock177) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock178 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock178) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock179 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock179) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock180 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock180) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock181 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock181) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock182 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock182) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock183 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock183) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock184 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock184) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock185 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock185) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock186 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock186) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock187 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock187) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock188 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock188) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock189 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock189) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock190 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock190) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock191 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock191) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group7_proof
end
