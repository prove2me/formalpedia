-- Prove2me | solution 1 for ZFC.mem_of_mem_sInter
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:57:36.755004+00:00
-- url     : https://prove2.me/submissions/5261017f-1a4d-49a8-8097-3831db9cb99b

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {x y z : ZFC} (hy : y ∈ ⋂₀ x) (hz : z ∈ x) : y ∈ z := by
  first | exact _root_.ZFSet.mem_of_mem_sInter | (apply _root_.ZFSet.mem_of_mem_sInter <;> assumption)


end ZFC
