-- Prove2me | solution 1 for ZFC.regularity
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:55:17.222956+00:00
-- url     : https://prove2.me/submissions/f039d24e-9d5c-4fc9-b09f-d95aba9afe62

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution (x : ZFC.{u}) (h : x ≠ ∅) : ∃ y ∈ x, x ∩ y = ∅ := by
  first | exact _root_.ZFSet.regularity | (apply _root_.ZFSet.regularity <;> assumption)


end ZFC
