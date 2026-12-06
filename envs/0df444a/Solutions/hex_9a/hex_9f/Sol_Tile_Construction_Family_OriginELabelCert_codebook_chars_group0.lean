-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group0
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:31:27.17725+00:00
-- url     : https://prove2.me/submissions/d51ee46d-426d-429f-982b-f8966f342519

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

theorem codebook_chars_raw0 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock0 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock0 := by decide +kernel

theorem codebook_chars_raw1 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock1 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock1 := by decide +kernel

theorem codebook_chars_raw2 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock2 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock2 := by decide +kernel

theorem codebook_chars_raw3 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock3 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock3 := by decide +kernel

theorem codebook_chars_raw4 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock4 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock4 := by decide +kernel

theorem codebook_chars_raw5 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock5 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock5 := by decide +kernel

theorem codebook_chars_raw6 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock6 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock6 := by decide +kernel

theorem codebook_chars_raw7 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock7 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock7 := by decide +kernel

theorem codebook_chars_raw8 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock8 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock8 := by decide +kernel

theorem codebook_chars_raw9 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock9 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock9 := by decide +kernel

theorem codebook_chars_raw10 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock10 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock10 := by decide +kernel

theorem codebook_chars_raw11 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock11 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock11 := by decide +kernel

theorem codebook_chars_raw12 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock12 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock12 := by decide +kernel

theorem codebook_chars_raw13 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock13 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock13 := by decide +kernel

theorem codebook_chars_raw14 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock14 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock14 := by decide +kernel

theorem codebook_chars_raw15 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock15 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock15 := by decide +kernel

theorem codebook_chars_raw16 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock16 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock16 := by decide +kernel

theorem codebook_chars_raw17 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock17 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock17 := by decide +kernel

theorem codebook_chars_raw18 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock18 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock18 := by decide +kernel

theorem codebook_chars_raw19 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock19 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock19 := by decide +kernel

theorem codebook_chars_raw20 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock20 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock20 := by decide +kernel

theorem codebook_chars_raw21 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock21 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock21 := by decide +kernel

theorem codebook_chars_raw22 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock22 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock22 := by decide +kernel

theorem codebook_chars_raw23 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock23 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock23 := by decide +kernel

theorem codebook_chars_group0_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock0 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock0) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock1 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock1) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock2 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock2) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock3 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock3) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock4 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock4) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock5 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock5) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock6 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock6) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock7 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock7) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock8 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock8) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock9 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock9) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock10 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock10) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock11 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock11) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock12 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock12) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock13 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock13) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock14 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock14) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock15 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock15) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock16 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock16) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock17 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock17) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock18 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock18) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock19 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock19) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock20 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock20) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock21 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock21) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock22 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock22) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock23 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock23) :=
  ⟨codebook_chars_raw0, codebook_chars_raw1, codebook_chars_raw2, codebook_chars_raw3, codebook_chars_raw4, codebook_chars_raw5, codebook_chars_raw6, codebook_chars_raw7, codebook_chars_raw8, codebook_chars_raw9, codebook_chars_raw10, codebook_chars_raw11, codebook_chars_raw12, codebook_chars_raw13, codebook_chars_raw14, codebook_chars_raw15, codebook_chars_raw16, codebook_chars_raw17, codebook_chars_raw18, codebook_chars_raw19, codebook_chars_raw20, codebook_chars_raw21, codebook_chars_raw22, codebook_chars_raw23⟩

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
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock0 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock0) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock1 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock1) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock2 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock2) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock3 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock3) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock4 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock4) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock5 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock5) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock6 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock6) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock7 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock7) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock8 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock8) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock9 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock9) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock10 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock10) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock11 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock11) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock12 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock12) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock13 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock13) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock14 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock14) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock15 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock15) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock16 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock16) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock17 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock17) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock18 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock18) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock19 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock19) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock20 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock20) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock21 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock21) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock22 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock22) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock23 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock23) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group0_proof
end
