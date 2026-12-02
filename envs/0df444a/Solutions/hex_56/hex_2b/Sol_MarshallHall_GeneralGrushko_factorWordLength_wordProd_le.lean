-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordLength_wordProd_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:57:17.716647+00:00
-- url     : https://prove2.me/submissions/f733cfd0-20fb-48ae-91e9-686e0e0322ba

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
theorem _root_.solution (u : List (Sum G H)) :
    factorWordLength (factorWordProd u) ≤ u.length := by
  classical
  exact Nat.find_min' (factorWordRepresented_exists (factorWordProd u)) ⟨u, rfl, rfl⟩
end MarshallHall.GeneralGrushko
