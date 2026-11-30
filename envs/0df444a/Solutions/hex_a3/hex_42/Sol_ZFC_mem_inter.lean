-- Prove2me | solution 1 for ZFC.mem_inter
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:48:15.365132+00:00
-- url     : https://prove2.me/submissions/22adff6e-d734-486f-9783-506fee3d5e2f

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u

variable {x y z : ZFC.{u}}
namespace ZFC

theorem _root_.solution : z ∈ x ∩ y ↔ z ∈ x ∧ z ∈ y := by
  exact _root_.ZFSet.mem_inter


end ZFC
