-- Prove2me | solution 1 for ZFC.mem_sInter
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:57:31.337155+00:00
-- url     : https://prove2.me/submissions/82b1659a-161e-4184-a69d-f0ab44e63af0

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {x y : ZFC} (h : x.Nonempty) : y ∈ ⋂₀ x ↔ ∀ z ∈ x, y ∈ z := by
  first | exact _root_.ZFSet.mem_sInter | (apply _root_.ZFSet.mem_sInter <;> assumption)


end ZFC
