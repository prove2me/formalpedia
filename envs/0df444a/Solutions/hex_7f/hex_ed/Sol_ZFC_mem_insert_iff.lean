-- Prove2me | solution 1 for ZFC.mem_insert_iff
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:52:27.101132+00:00
-- url     : https://prove2.me/submissions/3791e984-2906-4996-9c49-ae2fcb04c93d

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega


universe u
namespace ZFC

theorem _root_.solution {x y z : ZFC.{u}} : x ∈ insert y z ↔ x = y ∨ x ∈ z := by
  exact _root_.ZFSet.mem_insert_iff


end ZFC
