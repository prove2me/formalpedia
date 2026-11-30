-- Prove2me | solution 1 for ZFC.mem_asymm
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:48:39.829229+00:00
-- url     : https://prove2.me/submissions/6d021de6-402b-4495-903d-7bd51253daeb

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_67.hex_81.Def_ZFC_core


universe u
namespace ZFC

theorem _root_.solution {x y : ZFC} : x ∈ y → y ∉ x := by
  exact _root_.ZFSet.mem_asymm


end ZFC
