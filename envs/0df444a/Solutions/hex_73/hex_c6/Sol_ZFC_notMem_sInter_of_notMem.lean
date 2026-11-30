-- Prove2me | solution 1 for ZFC.notMem_sInter_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:58:14.740549+00:00
-- url     : https://prove2.me/submissions/f38138f7-8730-41b4-9117-d5b63ca00841

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {x y z : ZFC} (hy : y ∉ z) (hz : z ∈ x) : y ∉ ⋂₀ x := by
  first | exact _root_.ZFSet.notMem_sInter_of_notMem | (apply _root_.ZFSet.notMem_sInter_of_notMem <;> assumption)


end ZFC
