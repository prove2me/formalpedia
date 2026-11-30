-- Prove2me | solution 1 for ZFC.sInter_empty
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:39:47.617267+00:00
-- url     : https://prove2.me/submissions/9bcf8c73-f55e-483d-9878-d76e1253c444

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution : ⋂₀ (∅ : ZFC) = ∅ := by
  exact _root_.ZFSet.sInter_empty


end ZFC
