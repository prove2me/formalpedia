-- Prove2me | solution 1 for MarshallHall.abelianizedValue_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:07.684404+00:00
-- url     : https://prove2.me/submissions/4b044523-9820-4586-ac39-091dd526292e

import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko

set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall
namespace MarshallHall
theorem _root_.solution {α : Type u} (x y : FreeGroup α) :
    abelianizedValue (x * y) = abelianizedValue x + abelianizedValue y := by
  change Additive.ofMul (Abelianization.of (x * y)) = _
  rw [map_mul]
  rfl
end MarshallHall
