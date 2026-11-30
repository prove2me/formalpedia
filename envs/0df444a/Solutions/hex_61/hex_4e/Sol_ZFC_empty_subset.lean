-- Prove2me | solution 1 for ZFC.empty_subset
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:58:37.151191+00:00
-- url     : https://prove2.me/submissions/bd4c5d15-b18c-4630-9e46-9fb2040a744d

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_67.hex_81.Def_ZFC_core


universe u
namespace ZFC

theorem _root_.solution (x : ZFC.{u}) : (∅ : ZFC) ⊆ x := by
  first | exact _root_.ZFSet.empty_subset | (apply _root_.ZFSet.empty_subset <;> assumption)


end ZFC
