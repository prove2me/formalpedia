-- Prove2me | solution 1 for Tile.Construction.Origin.LabelChars.labelAt_chars
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:16:00.947345+00:00
-- url     : https://prove2.me/submissions/efd9d16c-69da-49d4-b84b-5e2bc10a2349

import Theorems.hex_01.hex_aa.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group5
import Definitions.hex_f1.hex_ed.Def_Tile_Construction_Origin_Ns_grp
import Theorems.hex_2a.hex_7d.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group6
import Theorems.hex_9a.hex_9f.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group0
import Theorems.hex_cb.hex_10.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group10
import Theorems.hex_8e.hex_32.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group4
import Theorems.hex_66.hex_08.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group9
import Theorems.hex_1a.hex_07.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group3
import Theorems.hex_a7.hex_83.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group8
import Theorems.hex_40.hex_a6.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group2
import Theorems.hex_5b.hex_5b.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group7
import Theorems.hex_47.hex_99.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group1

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

theorem size_tmap (f : α → β) : ∀ t : T α, (tmap f t).size = t.size
  | .leaf => rfl
  | .node _ _ _ _ => rfl

theorem get?_tmap (f : α → β) : ∀ (t : T α) (i : Nat), (tmap f t).get? i = (t.get? i).map f
  | .leaf, _ => rfl
  | .node n l v r, i => by
      simp only [tmap, T.get?, size_tmap]
      split_ifs
      · exact get?_tmap f l i
      · rfl
      · exact get?_tmap f r _

theorem codebook_chars_block0 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock0 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock0 :=
  codebook_chars_group0.1

theorem codebook_chars_block1 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock1 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock1 :=
  codebook_chars_group0.2.1

theorem codebook_chars_block2 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock2 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock2 :=
  codebook_chars_group0.2.2.1

theorem codebook_chars_block3 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock3 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock3 :=
  codebook_chars_group0.2.2.2.1

theorem codebook_chars_block4 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock4 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock4 :=
  codebook_chars_group0.2.2.2.2.1

theorem codebook_chars_block5 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock5 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock5 :=
  codebook_chars_group0.2.2.2.2.2.1

theorem codebook_chars_block6 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock6 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock6 :=
  codebook_chars_group0.2.2.2.2.2.2.1

theorem codebook_chars_block7 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock7 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock7 :=
  codebook_chars_group0.2.2.2.2.2.2.2.1

theorem codebook_chars_block8 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock8 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock8 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block9 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock9 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock9 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block10 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock10 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock10 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block11 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock11 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock11 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block12 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock12 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock12 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block13 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock13 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock13 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block14 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock14 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock14 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block15 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock15 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock15 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block16 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock16 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock16 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block17 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock17 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock17 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block18 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock18 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock18 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block19 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock19 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock19 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block20 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock20 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock20 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block21 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock21 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock21 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block22 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock22 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock22 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block23 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock23 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock23 :=
  codebook_chars_group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block24 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock24 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock24 :=
  codebook_chars_group1.1

theorem codebook_chars_block25 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock25 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock25 :=
  codebook_chars_group1.2.1

theorem codebook_chars_block26 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock26 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock26 :=
  codebook_chars_group1.2.2.1

theorem codebook_chars_block27 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock27 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock27 :=
  codebook_chars_group1.2.2.2.1

theorem codebook_chars_block28 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock28 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock28 :=
  codebook_chars_group1.2.2.2.2.1

theorem codebook_chars_block29 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock29 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock29 :=
  codebook_chars_group1.2.2.2.2.2.1

theorem codebook_chars_block30 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock30 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock30 :=
  codebook_chars_group1.2.2.2.2.2.2.1

theorem codebook_chars_block31 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock31 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock31 :=
  codebook_chars_group1.2.2.2.2.2.2.2.1

theorem codebook_chars_block32 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock32 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock32 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block33 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock33 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock33 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block34 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock34 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock34 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block35 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock35 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock35 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block36 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock36 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock36 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block37 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock37 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock37 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block38 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock38 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock38 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block39 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock39 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock39 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block40 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock40 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock40 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block41 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock41 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock41 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block42 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock42 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock42 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block43 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock43 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock43 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block44 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock44 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock44 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block45 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock45 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock45 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block46 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock46 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock46 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block47 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock47 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock47 :=
  codebook_chars_group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block48 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock48 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock48 :=
  codebook_chars_group2.1

theorem codebook_chars_block49 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock49 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock49 :=
  codebook_chars_group2.2.1

theorem codebook_chars_block50 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock50 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock50 :=
  codebook_chars_group2.2.2.1

theorem codebook_chars_block51 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock51 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock51 :=
  codebook_chars_group2.2.2.2.1

theorem codebook_chars_block52 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock52 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock52 :=
  codebook_chars_group2.2.2.2.2.1

theorem codebook_chars_block53 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock53 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock53 :=
  codebook_chars_group2.2.2.2.2.2.1

theorem codebook_chars_block54 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock54 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock54 :=
  codebook_chars_group2.2.2.2.2.2.2.1

theorem codebook_chars_block55 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock55 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock55 :=
  codebook_chars_group2.2.2.2.2.2.2.2.1

theorem codebook_chars_block56 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock56 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock56 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block57 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock57 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock57 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block58 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock58 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock58 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block59 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock59 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock59 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block60 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock60 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock60 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block61 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock61 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock61 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block62 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock62 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock62 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block63 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock63 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock63 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block64 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock64 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock64 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block65 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock65 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock65 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block66 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock66 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock66 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block67 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock67 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock67 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block68 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock68 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock68 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block69 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock69 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock69 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block70 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock70 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock70 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block71 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock71 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock71 :=
  codebook_chars_group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block72 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock72 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock72 :=
  codebook_chars_group3.1

theorem codebook_chars_block73 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock73 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock73 :=
  codebook_chars_group3.2.1

theorem codebook_chars_block74 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock74 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock74 :=
  codebook_chars_group3.2.2.1

theorem codebook_chars_block75 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock75 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock75 :=
  codebook_chars_group3.2.2.2.1

theorem codebook_chars_block76 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock76 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock76 :=
  codebook_chars_group3.2.2.2.2.1

theorem codebook_chars_block77 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock77 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock77 :=
  codebook_chars_group3.2.2.2.2.2.1

theorem codebook_chars_block78 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock78 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock78 :=
  codebook_chars_group3.2.2.2.2.2.2.1

theorem codebook_chars_block79 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock79 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock79 :=
  codebook_chars_group3.2.2.2.2.2.2.2.1

theorem codebook_chars_block80 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock80 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock80 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block81 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock81 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock81 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block82 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock82 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock82 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block83 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock83 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock83 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block84 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock84 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock84 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block85 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock85 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock85 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block86 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock86 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock86 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block87 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock87 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock87 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block88 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock88 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock88 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block89 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock89 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock89 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block90 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock90 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock90 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block91 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock91 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock91 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block92 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock92 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock92 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block93 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock93 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock93 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block94 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock94 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock94 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block95 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock95 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock95 :=
  codebook_chars_group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block96 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock96 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock96 :=
  codebook_chars_group4.1

theorem codebook_chars_block97 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock97 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock97 :=
  codebook_chars_group4.2.1

theorem codebook_chars_block98 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock98 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock98 :=
  codebook_chars_group4.2.2.1

theorem codebook_chars_block99 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock99 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock99 :=
  codebook_chars_group4.2.2.2.1

theorem codebook_chars_block100 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock100 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock100 :=
  codebook_chars_group4.2.2.2.2.1

theorem codebook_chars_block101 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock101 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock101 :=
  codebook_chars_group4.2.2.2.2.2.1

theorem codebook_chars_block102 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock102 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock102 :=
  codebook_chars_group4.2.2.2.2.2.2.1

theorem codebook_chars_block103 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock103 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock103 :=
  codebook_chars_group4.2.2.2.2.2.2.2.1

theorem codebook_chars_block104 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock104 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock104 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block105 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock105 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock105 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block106 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock106 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock106 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block107 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock107 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock107 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block108 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock108 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock108 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block109 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock109 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock109 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block110 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock110 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock110 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block111 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock111 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock111 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block112 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock112 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock112 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block113 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock113 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock113 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block114 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock114 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock114 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block115 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock115 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock115 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block116 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock116 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock116 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block117 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock117 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock117 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block118 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock118 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock118 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block119 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock119 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock119 :=
  codebook_chars_group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block120 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock120 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock120 :=
  codebook_chars_group5.1

theorem codebook_chars_block121 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock121 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock121 :=
  codebook_chars_group5.2.1

theorem codebook_chars_block122 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock122 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock122 :=
  codebook_chars_group5.2.2.1

theorem codebook_chars_block123 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock123 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock123 :=
  codebook_chars_group5.2.2.2.1

theorem codebook_chars_block124 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock124 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock124 :=
  codebook_chars_group5.2.2.2.2.1

theorem codebook_chars_block125 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock125 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock125 :=
  codebook_chars_group5.2.2.2.2.2.1

theorem codebook_chars_block126 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock126 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock126 :=
  codebook_chars_group5.2.2.2.2.2.2.1

theorem codebook_chars_block127 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock127 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock127 :=
  codebook_chars_group5.2.2.2.2.2.2.2.1

theorem codebook_chars_block128 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock128 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock128 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block129 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock129 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock129 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block130 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock130 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock130 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block131 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock131 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock131 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block132 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock132 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock132 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block133 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock133 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock133 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block134 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock134 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock134 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block135 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock135 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock135 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block136 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock136 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock136 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block137 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock137 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock137 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block138 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock138 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock138 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block139 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock139 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock139 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block140 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock140 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock140 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block141 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock141 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock141 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block142 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock142 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock142 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block143 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock143 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock143 :=
  codebook_chars_group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block144 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock144 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock144 :=
  codebook_chars_group6.1

theorem codebook_chars_block145 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock145 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock145 :=
  codebook_chars_group6.2.1

theorem codebook_chars_block146 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock146 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock146 :=
  codebook_chars_group6.2.2.1

theorem codebook_chars_block147 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock147 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock147 :=
  codebook_chars_group6.2.2.2.1

theorem codebook_chars_block148 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock148 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock148 :=
  codebook_chars_group6.2.2.2.2.1

theorem codebook_chars_block149 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock149 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock149 :=
  codebook_chars_group6.2.2.2.2.2.1

theorem codebook_chars_block150 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock150 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock150 :=
  codebook_chars_group6.2.2.2.2.2.2.1

theorem codebook_chars_block151 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock151 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock151 :=
  codebook_chars_group6.2.2.2.2.2.2.2.1

theorem codebook_chars_block152 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock152 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock152 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block153 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock153 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock153 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block154 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock154 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock154 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block155 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock155 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock155 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block156 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock156 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock156 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block157 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock157 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock157 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block158 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock158 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock158 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block159 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock159 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock159 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block160 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock160 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock160 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block161 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock161 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock161 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block162 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock162 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock162 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block163 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock163 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock163 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block164 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock164 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock164 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block165 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock165 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock165 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block166 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock166 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock166 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block167 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock167 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock167 :=
  codebook_chars_group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block168 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock168 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock168 :=
  codebook_chars_group7.1

theorem codebook_chars_block169 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock169 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock169 :=
  codebook_chars_group7.2.1

theorem codebook_chars_block170 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock170 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock170 :=
  codebook_chars_group7.2.2.1

theorem codebook_chars_block171 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock171 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock171 :=
  codebook_chars_group7.2.2.2.1

theorem codebook_chars_block172 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock172 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock172 :=
  codebook_chars_group7.2.2.2.2.1

theorem codebook_chars_block173 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock173 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock173 :=
  codebook_chars_group7.2.2.2.2.2.1

theorem codebook_chars_block174 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock174 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock174 :=
  codebook_chars_group7.2.2.2.2.2.2.1

theorem codebook_chars_block175 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock175 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock175 :=
  codebook_chars_group7.2.2.2.2.2.2.2.1

theorem codebook_chars_block176 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock176 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock176 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block177 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock177 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock177 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block178 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock178 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock178 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block179 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock179 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock179 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block180 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock180 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock180 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block181 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock181 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock181 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block182 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock182 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock182 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block183 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock183 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock183 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block184 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock184 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock184 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block185 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock185 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock185 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block186 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock186 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock186 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block187 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock187 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock187 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block188 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock188 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock188 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block189 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock189 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock189 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block190 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock190 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock190 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block191 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock191 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock191 :=
  codebook_chars_group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block192 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock192 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock192 :=
  codebook_chars_group8.1

theorem codebook_chars_block193 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock193 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock193 :=
  codebook_chars_group8.2.1

theorem codebook_chars_block194 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock194 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock194 :=
  codebook_chars_group8.2.2.1

theorem codebook_chars_block195 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock195 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock195 :=
  codebook_chars_group8.2.2.2.1

theorem codebook_chars_block196 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock196 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock196 :=
  codebook_chars_group8.2.2.2.2.1

theorem codebook_chars_block197 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock197 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock197 :=
  codebook_chars_group8.2.2.2.2.2.1

theorem codebook_chars_block198 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock198 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock198 :=
  codebook_chars_group8.2.2.2.2.2.2.1

theorem codebook_chars_block199 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock199 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock199 :=
  codebook_chars_group8.2.2.2.2.2.2.2.1

theorem codebook_chars_block200 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock200 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock200 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block201 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock201 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock201 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block202 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock202 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock202 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block203 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock203 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock203 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block204 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock204 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock204 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block205 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock205 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock205 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block206 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock206 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock206 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block207 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock207 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock207 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block208 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock208 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock208 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block209 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock209 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock209 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block210 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock210 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock210 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block211 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock211 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock211 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block212 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock212 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock212 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block213 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock213 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock213 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block214 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock214 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock214 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block215 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock215 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock215 :=
  codebook_chars_group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block216 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock216 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock216 :=
  codebook_chars_group9.1

theorem codebook_chars_block217 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock217 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock217 :=
  codebook_chars_group9.2.1

theorem codebook_chars_block218 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock218 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock218 :=
  codebook_chars_group9.2.2.1

theorem codebook_chars_block219 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock219 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock219 :=
  codebook_chars_group9.2.2.2.1

theorem codebook_chars_block220 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock220 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock220 :=
  codebook_chars_group9.2.2.2.2.1

theorem codebook_chars_block221 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock221 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock221 :=
  codebook_chars_group9.2.2.2.2.2.1

theorem codebook_chars_block222 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock222 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock222 :=
  codebook_chars_group9.2.2.2.2.2.2.1

theorem codebook_chars_block223 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock223 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock223 :=
  codebook_chars_group9.2.2.2.2.2.2.2.1

theorem codebook_chars_block224 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock224 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock224 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block225 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock225 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock225 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block226 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock226 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock226 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block227 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock227 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock227 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block228 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock228 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock228 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block229 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock229 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock229 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block230 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock230 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock230 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block231 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock231 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock231 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block232 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock232 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock232 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block233 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock233 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock233 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block234 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock234 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock234 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block235 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock235 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock235 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block236 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock236 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock236 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block237 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock237 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock237 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block238 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock238 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock238 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block239 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock239 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock239 :=
  codebook_chars_group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars_block240 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock240 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock240 :=
  codebook_chars_group10.1

theorem codebook_chars_block241 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock241 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock241 :=
  codebook_chars_group10.2.1

theorem codebook_chars_block242 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock242 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock242 :=
  codebook_chars_group10.2.2.1

theorem codebook_chars_block243 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock243 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock243 :=
  codebook_chars_group10.2.2.2.1

theorem codebook_chars_block244 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock244 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock244 :=
  codebook_chars_group10.2.2.2.2.1

theorem codebook_chars_block245 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock245 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock245 :=
  codebook_chars_group10.2.2.2.2.2.1

theorem codebook_chars_block246 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock246 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock246 :=
  codebook_chars_group10.2.2.2.2.2.2.1

theorem codebook_chars_block247 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock247 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock247 :=
  codebook_chars_group10.2.2.2.2.2.2.2.1

theorem codebook_chars_block248 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock248 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock248 :=
  codebook_chars_group10.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block249 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock249 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock249 :=
  codebook_chars_group10.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block250 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock250 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock250 :=
  codebook_chars_group10.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block251 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock251 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock251 :=
  codebook_chars_group10.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block252 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock252 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock252 :=
  codebook_chars_group10.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block253 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock253 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock253 :=
  codebook_chars_group10.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block254 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock254 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock254 :=
  codebook_chars_group10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem codebook_chars_block255 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock255 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock255 :=
  codebook_chars_group10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem codebook_chars : nativeLabelsTree = tmap String.ofList charsTree := by
  (simp only [Tile.Construction.Family.OriginEProbeData.nativeLabelsTree, charsTree, Tile.Construction.Family.OriginEProbeData.charsLabelsTree, tmap,
    codebook_chars_block0, codebook_chars_block1, codebook_chars_block2, codebook_chars_block3, codebook_chars_block4, codebook_chars_block5, codebook_chars_block6, codebook_chars_block7, codebook_chars_block8, codebook_chars_block9, codebook_chars_block10, codebook_chars_block11, codebook_chars_block12, codebook_chars_block13, codebook_chars_block14, codebook_chars_block15, codebook_chars_block16, codebook_chars_block17, codebook_chars_block18, codebook_chars_block19, codebook_chars_block20, codebook_chars_block21, codebook_chars_block22, codebook_chars_block23, codebook_chars_block24, codebook_chars_block25, codebook_chars_block26, codebook_chars_block27, codebook_chars_block28, codebook_chars_block29, codebook_chars_block30, codebook_chars_block31, codebook_chars_block32, codebook_chars_block33, codebook_chars_block34, codebook_chars_block35, codebook_chars_block36, codebook_chars_block37, codebook_chars_block38, codebook_chars_block39, codebook_chars_block40, codebook_chars_block41, codebook_chars_block42, codebook_chars_block43, codebook_chars_block44, codebook_chars_block45, codebook_chars_block46, codebook_chars_block47, codebook_chars_block48, codebook_chars_block49, codebook_chars_block50, codebook_chars_block51, codebook_chars_block52, codebook_chars_block53, codebook_chars_block54, codebook_chars_block55, codebook_chars_block56, codebook_chars_block57, codebook_chars_block58, codebook_chars_block59, codebook_chars_block60, codebook_chars_block61, codebook_chars_block62, codebook_chars_block63, codebook_chars_block64, codebook_chars_block65, codebook_chars_block66, codebook_chars_block67, codebook_chars_block68, codebook_chars_block69, codebook_chars_block70, codebook_chars_block71, codebook_chars_block72, codebook_chars_block73, codebook_chars_block74, codebook_chars_block75, codebook_chars_block76, codebook_chars_block77, codebook_chars_block78, codebook_chars_block79, codebook_chars_block80, codebook_chars_block81, codebook_chars_block82, codebook_chars_block83, codebook_chars_block84, codebook_chars_block85, codebook_chars_block86, codebook_chars_block87, codebook_chars_block88, codebook_chars_block89, codebook_chars_block90, codebook_chars_block91, codebook_chars_block92, codebook_chars_block93, codebook_chars_block94, codebook_chars_block95, codebook_chars_block96, codebook_chars_block97, codebook_chars_block98, codebook_chars_block99, codebook_chars_block100, codebook_chars_block101, codebook_chars_block102, codebook_chars_block103, codebook_chars_block104, codebook_chars_block105, codebook_chars_block106, codebook_chars_block107, codebook_chars_block108, codebook_chars_block109, codebook_chars_block110, codebook_chars_block111, codebook_chars_block112, codebook_chars_block113, codebook_chars_block114, codebook_chars_block115, codebook_chars_block116, codebook_chars_block117, codebook_chars_block118, codebook_chars_block119, codebook_chars_block120, codebook_chars_block121, codebook_chars_block122, codebook_chars_block123, codebook_chars_block124, codebook_chars_block125, codebook_chars_block126, codebook_chars_block127, codebook_chars_block128, codebook_chars_block129, codebook_chars_block130, codebook_chars_block131, codebook_chars_block132, codebook_chars_block133, codebook_chars_block134, codebook_chars_block135, codebook_chars_block136, codebook_chars_block137, codebook_chars_block138, codebook_chars_block139, codebook_chars_block140, codebook_chars_block141, codebook_chars_block142, codebook_chars_block143, codebook_chars_block144, codebook_chars_block145, codebook_chars_block146, codebook_chars_block147, codebook_chars_block148, codebook_chars_block149, codebook_chars_block150, codebook_chars_block151, codebook_chars_block152, codebook_chars_block153, codebook_chars_block154, codebook_chars_block155, codebook_chars_block156, codebook_chars_block157, codebook_chars_block158, codebook_chars_block159, codebook_chars_block160, codebook_chars_block161, codebook_chars_block162, codebook_chars_block163, codebook_chars_block164, codebook_chars_block165, codebook_chars_block166, codebook_chars_block167, codebook_chars_block168, codebook_chars_block169, codebook_chars_block170, codebook_chars_block171, codebook_chars_block172, codebook_chars_block173, codebook_chars_block174, codebook_chars_block175, codebook_chars_block176, codebook_chars_block177, codebook_chars_block178, codebook_chars_block179, codebook_chars_block180, codebook_chars_block181, codebook_chars_block182, codebook_chars_block183, codebook_chars_block184, codebook_chars_block185, codebook_chars_block186, codebook_chars_block187, codebook_chars_block188, codebook_chars_block189, codebook_chars_block190, codebook_chars_block191, codebook_chars_block192, codebook_chars_block193, codebook_chars_block194, codebook_chars_block195, codebook_chars_block196, codebook_chars_block197, codebook_chars_block198, codebook_chars_block199, codebook_chars_block200, codebook_chars_block201, codebook_chars_block202, codebook_chars_block203, codebook_chars_block204, codebook_chars_block205, codebook_chars_block206, codebook_chars_block207, codebook_chars_block208, codebook_chars_block209, codebook_chars_block210, codebook_chars_block211, codebook_chars_block212, codebook_chars_block213, codebook_chars_block214, codebook_chars_block215, codebook_chars_block216, codebook_chars_block217, codebook_chars_block218, codebook_chars_block219, codebook_chars_block220, codebook_chars_block221, codebook_chars_block222, codebook_chars_block223, codebook_chars_block224, codebook_chars_block225, codebook_chars_block226, codebook_chars_block227, codebook_chars_block228, codebook_chars_block229, codebook_chars_block230, codebook_chars_block231, codebook_chars_block232, codebook_chars_block233, codebook_chars_block234, codebook_chars_block235, codebook_chars_block236, codebook_chars_block237, codebook_chars_block238, codebook_chars_block239, codebook_chars_block240, codebook_chars_block241, codebook_chars_block242, codebook_chars_block243, codebook_chars_block244, codebook_chars_block245, codebook_chars_block246, codebook_chars_block247, codebook_chars_block248, codebook_chars_block249, codebook_chars_block250, codebook_chars_block251, codebook_chars_block252, codebook_chars_block253, codebook_chars_block254, codebook_chars_block255]) <;> rfl

theorem sub_snoc (p : List Bool) (b : Bool) (t : T (List Char)) :
    sub (p ++ [b]) t = child b (sub p t) := by
  simp [sub, List.foldl_append]

theorem wf_true : charsTree.wfB = true := by decide +kernel

theorem size_true : charsTree.size = 17931 := by decide +kernel

end Tile.Construction.Family.OriginELabelCert



end

-- source: Tile.Construction.Origin.LabelChars
section

set_option autoImplicit false

namespace Tile.Construction.Origin.LabelChars

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

export Tile.Construction.Family.OriginELabelCert (charsTree codebook_chars tmap size_tmap get?_tmap)

open Tile.Construction.Family.OriginELabelCert (child sub sub_snoc)

variable {α : Type}

theorem tall_get? (p : α → Bool) : ∀ (t : T α), tall p t = true → ∀ i v, t.get? i = some v →
    p v = true
  | .leaf, _, _, _, h => by cases h
  | .node n l v r, h, i, w, hw => by
      simp only [tall, Bool.and_eq_true] at h
      simp only [T.get?] at hw
      split_ifs at hw
      · exact tall_get? p l h.1.1 i w hw
      · cases hw; exact h.1.2
      · exact tall_get? p r h.2 _ w hw

theorem get?_isSome {t : T α} (hwf : t.wfB = true) {i : Nat} (hi : i < t.size) :
    ∃ v, t.get? i = some v := by
  rw [T.get?_eq _ hwf]
  rw [T.size_eq_length _ hwf] at hi
  exact ⟨_, List.getElem?_eq_getElem hi⟩

theorem tall_split (p : List Char → Bool) (t : T (List Char)) :
    tall p t = (tall p (child false t) && rootOk p t && tall p (child true t)) := by
  cases t with
  | leaf => rfl
  | node n l v r => simp only [tall, child, rootOk, Bool.false_eq_true, if_false, if_true]

theorem last_r0000 : tall lastOk (sub [false, false, false, false] charsTree) = true := by
    decide +kernel

theorem last_r0001 : tall lastOk (sub [false, false, false, true] charsTree) = true := by
    decide +kernel

theorem last_r0010 : tall lastOk (sub [false, false, true, false] charsTree) = true := by
    decide +kernel

theorem last_r0011 : tall lastOk (sub [false, false, true, true] charsTree) = true := by
    decide +kernel

theorem last_r0100 : tall lastOk (sub [false, true, false, false] charsTree) = true := by
    decide +kernel

theorem last_r0101 : tall lastOk (sub [false, true, false, true] charsTree) = true := by
    decide +kernel

theorem last_r0110 : tall lastOk (sub [false, true, true, false] charsTree) = true := by
    decide +kernel

theorem last_r0111 : tall lastOk (sub [false, true, true, true] charsTree) = true := by
    decide +kernel

theorem last_r1000 : tall lastOk (sub [true, false, false, false] charsTree) = true := by
    decide +kernel

theorem last_r1001 : tall lastOk (sub [true, false, false, true] charsTree) = true := by
    decide +kernel

theorem last_r1010 : tall lastOk (sub [true, false, true, false] charsTree) = true := by
    decide +kernel

theorem last_r1011 : tall lastOk (sub [true, false, true, true] charsTree) = true := by
    decide +kernel

theorem last_r1100 : tall lastOk (sub [true, true, false, false] charsTree) = true := by
    decide +kernel

theorem last_r1101 : tall lastOk (sub [true, true, false, true] charsTree) = true := by
    decide +kernel

theorem last_r1110 : tall lastOk (sub [true, true, true, false] charsTree) = true := by
    decide +kernel

theorem last_r1111 : tall lastOk (sub [true, true, true, true] charsTree) = true := by
    decide +kernel

theorem lastRoot_r000 : rootOk lastOk (sub [false, false, false] charsTree) = true := by
    decide +kernel

theorem last_r000 : tall lastOk (sub [false, false, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0000, last_r0001, lastRoot_r000,
      Bool.and_self]

theorem lastRoot_r001 : rootOk lastOk (sub [false, false, true] charsTree) = true := by
    decide +kernel

theorem last_r001 : tall lastOk (sub [false, false, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0010, last_r0011, lastRoot_r001,
      Bool.and_self]

theorem lastRoot_r010 : rootOk lastOk (sub [false, true, false] charsTree) = true := by
    decide +kernel

theorem last_r010 : tall lastOk (sub [false, true, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0100, last_r0101, lastRoot_r010,
      Bool.and_self]

theorem lastRoot_r011 : rootOk lastOk (sub [false, true, true] charsTree) = true := by
    decide +kernel

theorem last_r011 : tall lastOk (sub [false, true, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0110, last_r0111, lastRoot_r011,
      Bool.and_self]

theorem lastRoot_r100 : rootOk lastOk (sub [true, false, false] charsTree) = true := by
    decide +kernel

theorem last_r100 : tall lastOk (sub [true, false, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r1000, last_r1001, lastRoot_r100,
      Bool.and_self]

theorem lastRoot_r101 : rootOk lastOk (sub [true, false, true] charsTree) = true := by
    decide +kernel

theorem last_r101 : tall lastOk (sub [true, false, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r1010, last_r1011, lastRoot_r101,
      Bool.and_self]

theorem lastRoot_r110 : rootOk lastOk (sub [true, true, false] charsTree) = true := by
    decide +kernel

theorem last_r110 : tall lastOk (sub [true, true, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r1100, last_r1101, lastRoot_r110,
      Bool.and_self]

theorem lastRoot_r111 : rootOk lastOk (sub [true, true, true] charsTree) = true := by decide +kernel

theorem last_r111 : tall lastOk (sub [true, true, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r1110, last_r1111, lastRoot_r111,
      Bool.and_self]

theorem lastRoot_r00 : rootOk lastOk (sub [false, false] charsTree) = true := by decide +kernel

theorem last_r00 : tall lastOk (sub [false, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r000, last_r001, lastRoot_r00, Bool.and_self]

theorem lastRoot_r01 : rootOk lastOk (sub [false, true] charsTree) = true := by decide +kernel

theorem last_r01 : tall lastOk (sub [false, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r010, last_r011, lastRoot_r01, Bool.and_self]

theorem lastRoot_r10 : rootOk lastOk (sub [true, false] charsTree) = true := by decide +kernel

theorem last_r10 : tall lastOk (sub [true, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r100, last_r101, lastRoot_r10, Bool.and_self]

theorem lastRoot_r11 : rootOk lastOk (sub [true, true] charsTree) = true := by decide +kernel

theorem last_r11 : tall lastOk (sub [true, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r110, last_r111, lastRoot_r11, Bool.and_self]

theorem lastRoot_r0 : rootOk lastOk (sub [false] charsTree) = true := by decide +kernel

theorem last_r0 : tall lastOk (sub [false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r00, last_r01, lastRoot_r0, Bool.and_self]

theorem lastRoot_r1 : rootOk lastOk (sub [true] charsTree) = true := by decide +kernel

theorem last_r1 : tall lastOk (sub [true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r10, last_r11, lastRoot_r1, Bool.and_self]

theorem lastRoot_r : rootOk lastOk (sub [] charsTree) = true := by decide +kernel

theorem last_r : tall lastOk (sub [] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0, last_r1, lastRoot_r, Bool.and_self]

/-- The tree checks, assembled from the checks above. -/
theorem charsCheck_true : charsCheck = true := by
  have hl : tall lastOk charsTree = true := last_r
  simp [charsCheck, Tile.Construction.Family.OriginELabelCert.wf_true,
      Tile.Construction.Family.OriginELabelCert.size_true, hl]

/-- **Label `i` is `String.ofList` of its character list.** -/
theorem labelAt_chars_proof (i : Nat) (hi : i < 17931) :
    ∃ l, charsTree.get? i = some l ∧ labelAt i = String.ofList l ∧ l.getLast? = some ']' := by
  have h := charsCheck_true
  simp only [charsCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hwf, hsz⟩, hall⟩ := h
  obtain ⟨l, hl⟩ := get?_isSome hwf (by rw [hsz]; exact hi)
  refine ⟨l, hl, ?_, ?_⟩
  · unfold labelAt
    rw [codebook_chars, get?_tmap, hl]
    rfl
  · simpa [lastOk] using tall_get? _ charsTree hall i l hl

end Tile.Construction.Origin.LabelChars



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Origin in
open Tile.Construction.Origin.LabelChars in
open Lean in
open Elab in
open Command in
open Meta in
open Tile.Checker.IndexTree in
open Tile.Construction.Family.OriginELabelBase (labelAt) in
open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree) in
open Tile.Construction.Family.OriginELabelCert (child sub) in
theorem solution :
    ∀ (i : Nat) (hi : i < 17931),
    ∃ l, charsTree.get? i = some l ∧ labelAt i = String.ofList l ∧ l.getLast? = some ']' :=
  @Tile.Construction.Origin.LabelChars.labelAt_chars_proof
end
