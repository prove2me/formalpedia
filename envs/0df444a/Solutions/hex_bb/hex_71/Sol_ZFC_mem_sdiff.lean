-- Prove2me | solution 1 for ZFC.mem_sdiff
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:48:11.711522+00:00
-- url     : https://prove2.me/submissions/769dba28-0b46-4c33-a447-8aec2f193278

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u

variable {x y z : ZFC.{u}}
namespace ZFC

theorem _root_.solution : z ∈ x \ y ↔ z ∈ x ∧ z ∉ y := by
  exact _root_.ZFSet.mem_sdiff


end ZFC
