-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.Lift1J.allShapes
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:35:57.008367+00:00
-- url     : https://prove2.me/submissions/0d6e0251-15d2-4b41-8c64-5cf37fc05ae9

import Definitions.hex_60.hex_b5.Def_Tile_Construction_Passes_Lift_Lift1JBase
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
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem shapeOK_sound {p : Parity} {b w : Bool} (h : shapeOK p b w = true) : ShapeFacts p b w := by
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hf, ht⟩, hnd⟩, hcells⟩, hends⟩, hslab⟩ := h
  simp only [cellsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at hcells
  simp only [endsOK, Bool.and_eq_true] at hends
  refine ⟨fun final => by cases final <;> assumption, hnd, hcells.1,
    fun en hen => ?_, ?_, ?_, fun en hen => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcells.2 en hen
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, -⟩ := hends
    cases hh : (ents p b w).head? with
    | none => rw [hh] at h1; exact absurd h1 (by simp)
    | some en =>
      rw [hh] at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨en, rfl, h1.1, tileEqB_sound h1.2 ▸ rfl⟩
  · obtain ⟨-, h2⟩ := hends
    cases hh : (ents p b w).getLast? with
    | none => rw [hh] at h2; exact absurd h2 (by simp)
    | some en =>
      rw [hh] at h2
      simp only [beq_iff_eq] at h2
      exact ⟨en, rfl, h2⟩
  · have := (List.all_eq_true.mp hslab) en hen
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, fun hx => ?_, fun hx => ?_⟩
    · rcases h2 with h2 | h2
      · exact absurd hx h2
      · exact h2
    · rcases h3 with h3 | h3
      · exact absurd hx h3
      · exact h3

theorem shape_e_ff : shapeOK .even false false = true := by decide +kernel

theorem shape_e_ft : shapeOK .even false true = true := by decide +kernel

theorem shape_e_tf : shapeOK .even true false = true := by decide +kernel

theorem shape_e_tt : shapeOK .even true true = true := by decide +kernel

theorem shape_o_ff : shapeOK .odd false false = true := by decide +kernel

theorem shape_o_ft : shapeOK .odd false true = true := by decide +kernel

theorem shape_o_tf : shapeOK .odd true false = true := by decide +kernel

theorem shape_o_tt : shapeOK .odd true true = true := by decide +kernel

/-- **All eight station shapes pass the check.** -/
theorem allShapes_proof : AllShapes := by
  intro p b w
  apply shapeOK_sound
  cases p <;> cases b <;> cases w
  · exact shape_e_ff
  · exact shape_e_ft
  · exact shape_e_tf
  · exact shape_e_tt
  · exact shape_o_ff
  · exact shape_o_ft
  · exact shape_o_tf
  · exact shape_o_tt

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
    AllShapes :=
  @Tile.Construction.Passes.Lift.Lift1J.allShapes_proof
end
