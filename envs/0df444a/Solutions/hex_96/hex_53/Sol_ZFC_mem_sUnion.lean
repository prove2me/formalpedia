-- Prove2me | solution 1 for ZFC.mem_sUnion
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:35:14.09859+00:00
-- url     : https://prove2.me/submissions/022d40e0-388b-4e71-badb-a59bb80176ba

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {x y : ZFC.{u}} : y ∈ ⋃₀ x ↔ ∃ z ∈ x, y ∈ z := by
  exact _root_.ZFSet.mem_sUnion


end ZFC
