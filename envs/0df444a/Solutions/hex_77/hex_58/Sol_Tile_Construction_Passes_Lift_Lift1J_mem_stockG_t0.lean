-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.Lift1J.mem_stockG_t0
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:46:35.684948+00:00
-- url     : https://prove2.me/submissions/fe881331-2cc4-4902-902f-d9410b5559dc

import Definitions.hex_60.hex_b5.Def_Tile_Construction_Passes_Lift_Lift1JBase
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

/-- Membership in the image of a filtered `Finset.univ`, at a variable index type. -/
theorem mem_univ_filter_image_of {α β : Type _} {inst : Fintype α} {dec : DecidableEq β}
    {P : α → Prop} {decP : DecidablePred P} {g : α → β} (a : α) (h : P a) :
    g a ∈ ((@Finset.univ α inst).filter P).image g :=
  Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩, rfl⟩

theorem mem_stockG_t0_proof (p : Parity) (x : State)
    (h : (Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey x).isSome = true) :
    t0Tile p x ∈ stockG := by
  unfold stockG
  rw [Finset.mem_union]
  exact Or.inr (mem_univ_filter_image_of (g := fun px => t0Tile px.1 px.2) (p, x) h)

end Tile.Construction.Passes.Lift.Lift1J



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.Lift1J in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf) in
open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos) in
open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount) in
open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount) in
open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor) in
open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn) in
open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint) in
open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P) in
open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint) in
theorem solution :
    ∀ (p : Parity) (x : State)
    (h : (Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey x).isSome = true),
    t0Tile p x ∈ stockG :=
  @Tile.Construction.Passes.Lift.Lift1J.mem_stockG_t0_proof
end
