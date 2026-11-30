-- Prove2me | solution 1 for ZFC.mem_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:52:07.065906+00:00
-- url     : https://prove2.me/submissions/7436ca5f-59c3-43fc-87e8-b5839834e8f6

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega


universe u
namespace ZFC

theorem _root_.solution {x y : ZFC.{u}} : x ∈ ({y} : ZFC.{u}) ↔ x = y := by
  exact _root_.ZFSet.mem_singleton


end ZFC
