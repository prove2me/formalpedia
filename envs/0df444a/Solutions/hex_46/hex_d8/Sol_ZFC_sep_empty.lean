-- Prove2me | solution 1 for ZFC.sep_empty
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:53:16.098136+00:00
-- url     : https://prove2.me/submissions/dbca712f-9bd9-4f3c-a86f-ffa0a4e8afda

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution (p : ZFC → Prop) : (∅ : ZFC).sep p = ∅ := by
  first | exact _root_.ZFSet.sep_empty | (apply _root_.ZFSet.sep_empty <;> assumption)


end ZFC
