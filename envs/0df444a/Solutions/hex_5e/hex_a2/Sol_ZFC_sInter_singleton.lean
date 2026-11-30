-- Prove2me | solution 1 for ZFC.sInter_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:48:08.516176+00:00
-- url     : https://prove2.me/submissions/09901b05-9191-4f53-a48b-8a2eb14041fb

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {x : ZFC.{u}} : ⋂₀ ({x} : ZFC) = x := by
  exact _root_.ZFSet.sInter_singleton


end ZFC
