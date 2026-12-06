-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:35:10.223854+00:00
-- url     : https://prove2.me/submissions/a497065e-6e3a-4583-b5b9-bd9dbae3e79b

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

theorem codebook_chars_raw216 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock216 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock216 := by decide +kernel

theorem codebook_chars_raw217 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock217 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock217 := by decide +kernel

theorem codebook_chars_raw218 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock218 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock218 := by decide +kernel

theorem codebook_chars_raw219 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock219 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock219 := by decide +kernel

theorem codebook_chars_raw220 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock220 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock220 := by decide +kernel

theorem codebook_chars_raw221 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock221 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock221 := by decide +kernel

theorem codebook_chars_raw222 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock222 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock222 := by decide +kernel

theorem codebook_chars_raw223 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock223 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock223 := by decide +kernel

theorem codebook_chars_raw224 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock224 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock224 := by decide +kernel

theorem codebook_chars_raw225 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock225 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock225 := by decide +kernel

theorem codebook_chars_raw226 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock226 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock226 := by decide +kernel

theorem codebook_chars_raw227 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock227 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock227 := by decide +kernel

theorem codebook_chars_raw228 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock228 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock228 := by decide +kernel

theorem codebook_chars_raw229 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock229 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock229 := by decide +kernel

theorem codebook_chars_raw230 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock230 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock230 := by decide +kernel

theorem codebook_chars_raw231 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock231 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock231 := by decide +kernel

theorem codebook_chars_raw232 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock232 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock232 := by decide +kernel

theorem codebook_chars_raw233 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock233 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock233 := by decide +kernel

theorem codebook_chars_raw234 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock234 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock234 := by decide +kernel

theorem codebook_chars_raw235 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock235 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock235 := by decide +kernel

theorem codebook_chars_raw236 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock236 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock236 := by decide +kernel

theorem codebook_chars_raw237 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock237 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock237 := by decide +kernel

theorem codebook_chars_raw238 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock238 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock238 := by decide +kernel

theorem codebook_chars_raw239 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock239 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock239 := by decide +kernel

theorem codebook_chars_group9_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock216 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock216) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock217 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock217) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock218 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock218) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock219 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock219) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock220 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock220) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock221 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock221) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock222 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock222) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock223 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock223) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock224 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock224) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock225 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock225) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock226 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock226) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock227 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock227) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock228 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock228) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock229 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock229) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock230 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock230) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock231 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock231) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock232 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock232) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock233 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock233) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock234 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock234) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock235 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock235) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock236 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock236) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock237 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock237) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock238 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock238) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock239 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock239) :=
  ⟨codebook_chars_raw216, codebook_chars_raw217, codebook_chars_raw218, codebook_chars_raw219, codebook_chars_raw220, codebook_chars_raw221, codebook_chars_raw222, codebook_chars_raw223, codebook_chars_raw224, codebook_chars_raw225, codebook_chars_raw226, codebook_chars_raw227, codebook_chars_raw228, codebook_chars_raw229, codebook_chars_raw230, codebook_chars_raw231, codebook_chars_raw232, codebook_chars_raw233, codebook_chars_raw234, codebook_chars_raw235, codebook_chars_raw236, codebook_chars_raw237, codebook_chars_raw238, codebook_chars_raw239⟩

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
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock216 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock216) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock217 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock217) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock218 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock218) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock219 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock219) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock220 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock220) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock221 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock221) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock222 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock222) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock223 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock223) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock224 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock224) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock225 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock225) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock226 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock226) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock227 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock227) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock228 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock228) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock229 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock229) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock230 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock230) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock231 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock231) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock232 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock232) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock233 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock233) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock234 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock234) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock235 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock235) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock236 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock236) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock237 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock237) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock238 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock238) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock239 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock239) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group9_proof
end
