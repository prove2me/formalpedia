-- Prove2me | solution 1 for ZFC.mem_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:52:53.130569+00:00
-- url     : https://prove2.me/submissions/27e67a42-f573-400a-9534-066ab03ef4eb

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_58.hex_59.Def_ZFC_range_iUnion
import Mathlib.Logic.Small.Basic


universe u

variable {α : Type*} [Small.{u} α]
namespace ZFC

theorem _root_.solution {f : α → ZFC.{u}} {x : ZFC.{u}} : x ∈ ⋃ i, f i ↔ ∃ i, x ∈ f i := by
  exact _root_.ZFSet.mem_iUnion


end ZFC
