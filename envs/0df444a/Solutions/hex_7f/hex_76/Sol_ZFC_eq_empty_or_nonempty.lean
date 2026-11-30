-- Prove2me | solution 1 for ZFC.eq_empty_or_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:58:20.633026+00:00
-- url     : https://prove2.me/submissions/6e7a0071-0298-4527-8095-81d562e7d24b

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_67.hex_81.Def_ZFC_core


universe u
namespace ZFC

theorem _root_.solution (u : ZFC) : u = ∅ ∨ u.Nonempty := by
  first | exact _root_.ZFSet.eq_empty_or_nonempty | (apply _root_.ZFSet.eq_empty_or_nonempty <;> assumption)


end ZFC
