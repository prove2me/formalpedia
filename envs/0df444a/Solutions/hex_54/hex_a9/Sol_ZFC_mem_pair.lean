-- Prove2me | solution 1 for ZFC.mem_pair
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:52:33.139827+00:00
-- url     : https://prove2.me/submissions/2a418a68-abf8-4f9e-b24e-f5a578f55144

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega


universe u
namespace ZFC

theorem _root_.solution {x y z : ZFC.{u}} : x ∈ ({y, z} : ZFC) ↔ x = y ∨ x = z := by
  exact _root_.ZFSet.mem_pair


end ZFC
