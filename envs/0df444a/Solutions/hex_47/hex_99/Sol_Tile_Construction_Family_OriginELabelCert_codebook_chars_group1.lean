-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:31:30.415222+00:00
-- url     : https://prove2.me/submissions/d8cf9d3b-c542-42dc-9b98-25f8d4df1cf2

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

theorem codebook_chars_raw24 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock24 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock24 := by decide +kernel

theorem codebook_chars_raw25 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock25 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock25 := by decide +kernel

theorem codebook_chars_raw26 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock26 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock26 := by decide +kernel

theorem codebook_chars_raw27 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock27 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock27 := by decide +kernel

theorem codebook_chars_raw28 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock28 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock28 := by decide +kernel

theorem codebook_chars_raw29 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock29 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock29 := by decide +kernel

theorem codebook_chars_raw30 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock30 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock30 := by decide +kernel

theorem codebook_chars_raw31 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock31 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock31 := by decide +kernel

theorem codebook_chars_raw32 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock32 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock32 := by decide +kernel

theorem codebook_chars_raw33 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock33 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock33 := by decide +kernel

theorem codebook_chars_raw34 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock34 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock34 := by decide +kernel

theorem codebook_chars_raw35 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock35 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock35 := by decide +kernel

theorem codebook_chars_raw36 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock36 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock36 := by decide +kernel

theorem codebook_chars_raw37 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock37 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock37 := by decide +kernel

theorem codebook_chars_raw38 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock38 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock38 := by decide +kernel

theorem codebook_chars_raw39 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock39 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock39 := by decide +kernel

theorem codebook_chars_raw40 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock40 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock40 := by decide +kernel

theorem codebook_chars_raw41 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock41 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock41 := by decide +kernel

theorem codebook_chars_raw42 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock42 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock42 := by decide +kernel

theorem codebook_chars_raw43 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock43 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock43 := by decide +kernel

theorem codebook_chars_raw44 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock44 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock44 := by decide +kernel

theorem codebook_chars_raw45 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock45 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock45 := by decide +kernel

theorem codebook_chars_raw46 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock46 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock46 := by decide +kernel

theorem codebook_chars_raw47 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock47 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock47 := by decide +kernel

theorem codebook_chars_group1_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock24 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock24) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock25 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock25) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock26 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock26) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock27 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock27) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock28 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock28) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock29 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock29) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock30 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock30) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock31 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock31) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock32 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock32) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock33 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock33) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock34 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock34) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock35 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock35) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock36 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock36) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock37 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock37) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock38 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock38) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock39 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock39) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock40 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock40) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock41 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock41) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock42 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock42) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock43 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock43) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock44 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock44) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock45 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock45) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock46 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock46) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock47 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock47) :=
  ⟨codebook_chars_raw24, codebook_chars_raw25, codebook_chars_raw26, codebook_chars_raw27, codebook_chars_raw28, codebook_chars_raw29, codebook_chars_raw30, codebook_chars_raw31, codebook_chars_raw32, codebook_chars_raw33, codebook_chars_raw34, codebook_chars_raw35, codebook_chars_raw36, codebook_chars_raw37, codebook_chars_raw38, codebook_chars_raw39, codebook_chars_raw40, codebook_chars_raw41, codebook_chars_raw42, codebook_chars_raw43, codebook_chars_raw44, codebook_chars_raw45, codebook_chars_raw46, codebook_chars_raw47⟩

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
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock24 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock24) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock25 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock25) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock26 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock26) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock27 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock27) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock28 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock28) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock29 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock29) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock30 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock30) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock31 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock31) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock32 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock32) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock33 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock33) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock34 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock34) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock35 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock35) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock36 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock36) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock37 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock37) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock38 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock38) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock39 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock39) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock40 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock40) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock41 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock41) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock42 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock42) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock43 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock43) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock44 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock44) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock45 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock45) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock46 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock46) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock47 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock47) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group1_proof
end
