-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordLength_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:49.958367+00:00
-- url     : https://prove2.me/submissions/5375861a-78a2-46e2-bf3e-301a3a542205

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral

set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (x : G ∗ H) :
    factorWordRepresented x (factorWordLength x) := by
  classical
  exact Nat.find_spec (factorWordRepresented_exists x)
end MarshallHall.GeneralGrushko
