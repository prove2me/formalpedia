-- Prove2me | solution 1 for BorsukRetracts.functor_map_retract
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:11:03.263951+00:00
-- url     : https://prove2.me/submissions/151eed9f-d84a-41b1-bdc7-76f489c7de7f

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.CategoryTheory.Retract
open CategoryTheory

open BorsukRetracts

theorem solution {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (i : Y ⟶ X) (r : X ⟶ Y) (h : i ≫ r = 𝟙 Y) :
    F.map i ≫ F.map r = 𝟙 (F.obj Y) := by
  rw [← F.map_comp, h, F.map_id]
