-- Prove2me | solution 1 for ZFC.mem_powerset
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:48:23.757137+00:00
-- url     : https://prove2.me/submissions/3cd9dae3-8bd0-421f-afa1-e4d20817c278

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {x y : ZFC.{u}} : y ∈ powerset x ↔ y ⊆ x := by
  exact _root_.ZFSet.mem_powerset


end ZFC
