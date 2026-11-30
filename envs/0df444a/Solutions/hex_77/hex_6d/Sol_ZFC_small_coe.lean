-- Prove2me | solution 1 for ZFC.small_coe
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T13:29:06.721515+00:00
-- url     : https://prove2.me/submissions/ef064427-df89-420b-8751-6da595879f07

import Definitions.hex_67.hex_81.Def_ZFC_core
import Mathlib.Logic.Small.Basic


universe u
namespace ZFC

theorem _root_.solution (x : ZFC.{u}) : Small.{u} x := by
  exact Quotient.inductionOn x fun a => by
    let f (i : a.Type) : mk a := ⟨mk (a.Func i), PSet.func_mem a i⟩
    suffices Function.Surjective f by exact small_of_surjective this
    rintro ⟨y, hb⟩
    induction y using Quotient.inductionOn
    obtain ⟨i, h⟩ := hb
    exact ⟨i, Subtype.coe_injective (Quotient.sound h.symm)⟩


end ZFC
