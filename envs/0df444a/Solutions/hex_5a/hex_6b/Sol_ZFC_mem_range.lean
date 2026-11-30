-- Prove2me | solution 1 for ZFC.mem_range
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:53:01.993831+00:00
-- url     : https://prove2.me/submissions/36d5769e-ff9b-4ea6-8cd7-27db7aa0bac0

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_58.hex_59.Def_ZFC_range_iUnion
import Mathlib.Logic.Small.Basic


universe u

variable {α : Type*} [Small.{u} α]
namespace ZFC

theorem _root_.solution {f : α → ZFC.{u}} {x : ZFC.{u}} : x ∈ range f ↔ ∃ i, f i = x := by
  exact _root_.ZFSet.mem_range


end ZFC
