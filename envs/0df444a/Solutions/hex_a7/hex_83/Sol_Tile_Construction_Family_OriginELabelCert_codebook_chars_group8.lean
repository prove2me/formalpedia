-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:40:51.51915+00:00
-- url     : https://prove2.me/submissions/710446a6-7795-4683-a1d5-a24ef1ae7327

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

theorem codebook_chars_raw192 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock192 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock192 := by decide +kernel

theorem codebook_chars_raw193 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock193 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock193 := by decide +kernel

theorem codebook_chars_raw194 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock194 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock194 := by decide +kernel

theorem codebook_chars_raw195 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock195 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock195 := by decide +kernel

theorem codebook_chars_raw196 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock196 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock196 := by decide +kernel

theorem codebook_chars_raw197 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock197 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock197 := by decide +kernel

theorem codebook_chars_raw198 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock198 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock198 := by decide +kernel

theorem codebook_chars_raw199 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock199 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock199 := by decide +kernel

theorem codebook_chars_raw200 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock200 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock200 := by decide +kernel

theorem codebook_chars_raw201 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock201 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock201 := by decide +kernel

theorem codebook_chars_raw202 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock202 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock202 := by decide +kernel

theorem codebook_chars_raw203 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock203 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock203 := by decide +kernel

theorem codebook_chars_raw204 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock204 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock204 := by decide +kernel

theorem codebook_chars_raw205 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock205 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock205 := by decide +kernel

theorem codebook_chars_raw206 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock206 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock206 := by decide +kernel

theorem codebook_chars_raw207 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock207 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock207 := by decide +kernel

theorem codebook_chars_raw208 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock208 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock208 := by decide +kernel

theorem codebook_chars_raw209 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock209 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock209 := by decide +kernel

theorem codebook_chars_raw210 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock210 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock210 := by decide +kernel

theorem codebook_chars_raw211 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock211 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock211 := by decide +kernel

theorem codebook_chars_raw212 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock212 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock212 := by decide +kernel

theorem codebook_chars_raw213 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock213 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock213 := by decide +kernel

theorem codebook_chars_raw214 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock214 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock214 := by decide +kernel

theorem codebook_chars_raw215 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock215 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock215 := by decide +kernel

theorem codebook_chars_group8_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock192 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock192) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock193 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock193) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock194 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock194) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock195 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock195) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock196 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock196) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock197 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock197) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock198 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock198) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock199 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock199) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock200 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock200) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock201 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock201) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock202 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock202) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock203 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock203) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock204 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock204) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock205 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock205) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock206 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock206) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock207 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock207) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock208 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock208) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock209 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock209) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock210 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock210) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock211 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock211) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock212 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock212) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock213 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock213) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock214 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock214) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock215 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock215) :=
  ⟨codebook_chars_raw192, codebook_chars_raw193, codebook_chars_raw194, codebook_chars_raw195, codebook_chars_raw196, codebook_chars_raw197, codebook_chars_raw198, codebook_chars_raw199, codebook_chars_raw200, codebook_chars_raw201, codebook_chars_raw202, codebook_chars_raw203, codebook_chars_raw204, codebook_chars_raw205, codebook_chars_raw206, codebook_chars_raw207, codebook_chars_raw208, codebook_chars_raw209, codebook_chars_raw210, codebook_chars_raw211, codebook_chars_raw212, codebook_chars_raw213, codebook_chars_raw214, codebook_chars_raw215⟩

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
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock192 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock192) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock193 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock193) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock194 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock194) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock195 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock195) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock196 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock196) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock197 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock197) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock198 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock198) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock199 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock199) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock200 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock200) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock201 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock201) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock202 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock202) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock203 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock203) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock204 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock204) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock205 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock205) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock206 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock206) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock207 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock207) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock208 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock208) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock209 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock209) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock210 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock210) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock211 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock211) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock212 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock212) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock213 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock213) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock214 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock214) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock215 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock215) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group8_proof
end
