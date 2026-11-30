-- Prove2me | solution 1 for ZFC.eq_empty
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:58:25.669367+00:00
-- url     : https://prove2.me/submissions/3a33ac84-87a3-44b8-9376-64a683932e2d

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_67.hex_81.Def_ZFC_core


universe u
namespace ZFC

theorem _root_.solution (x : ZFC.{u}) : x = ∅ ↔ ∀ y : ZFC.{u}, y ∉ x := by
  first | exact _root_.ZFSet.eq_empty | (apply _root_.ZFSet.eq_empty <;> assumption)


end ZFC
