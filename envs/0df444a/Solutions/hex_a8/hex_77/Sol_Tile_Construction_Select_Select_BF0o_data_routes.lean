-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF0o.data_routes
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:42:03.9583+00:00
-- url     : https://prove2.me/submissions/fcf69751-3530-442b-a815-a8ecae40c844

import Theorems.hex_80.hex_97.Thm_Tile_Construction_Select_Select_BF0o_data_route_ft1
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.TreeStockFast
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

theorem tripleKey_injective : Function.Injective tripleKey := by
  intro p q h
  simp only [tripleKey, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem tripleKey_eq_iff (p q : Position 3) : tripleKey p = tripleKey q ↔ p = q :=
    tripleKey_injective.eq_iff

theorem mem_map_tripleKey (p : Position 3) (l : List (Position 3)) :
    tripleKey p ∈ l.map tripleKey ↔ p ∈ l := List.mem_map_of_injective tripleKey_injective

namespace Stock

variable (s : Stock)

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Select.Fast
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Checker.IndexTree

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT optsT keyT_eq optsT_eq build build_spec)

section Tree

variable (t : T Rec)

end Tree

namespace Data

variable (D : Data) (h : TreeOK D)

include h

end Data

section Codes

variable {σ : Type}

end Codes

section Fast

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Fast

section Cells

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (tripleKey tripleKey_eq_iff mem_map_tripleKey)

theorem routeDirectionF_eq (current next : Position 3) :
    routeDirectionF current next = routeDirection current next := by
  unfold routeDirectionF routeDirection
  simp only [tripleKey_eq_iff]

namespace Data

variable (D : Data)

theorem othersF_eq (occ : List (Position 3)) (p : Position 3) (κ : Kind) (o : Direction 3) :
    D.othersF (occ.map tripleKey) p κ o = D.othersB occ p κ o := by
  simp only [othersF, othersB, mem_map_tripleKey]

/-- **The triple route check computes the same Boolean as `routeB`.** -/
theorem routeF_eq (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      D.routeF b bp final (occ.map tripleKey) l = D.routeB b bp final occ l
  | [], _ => rfl
  | [x], occ => by
      simp only [routeF, routeB, mem_map_tripleKey, othersF_eq]
  | x :: y :: rest, occ => by
      have ih := routeF_eq b bp final (y :: rest) (x.1 :: occ)
      simp only [List.map_cons] at ih
      obtain ⟨py, κy, my⟩ := y
      cases my <;>
        simp only [routeF, routeB, routeDirectionF_eq, tripleKey_eq_iff, mem_map_tripleKey,
            othersF_eq, ih]

end Data

end Cells

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_route_ff0 : data.routeB false false false (occList false false) (data.slots false false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_ff1 : data.routeB false false true (occList false true) (data.slots false false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_ft0 : data.routeB false true false (occList false false) (data.slots false true) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_tf0 : data.routeB true false false (occList true false) (data.slots true false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_tf1 : data.routeB true false true (occList true true) (data.slots true false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_tt0 : data.routeB true true false (occList true false) (data.slots true true) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_route_tt1 : data.routeB true true true (occList true true) (data.slots true true) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

/-- **The BF0o routes**: along each of the four shapes, for both exits, every
step is a unique-receiver step or the choice step. -/
theorem data_routes_proof : ∀ b bp final : Bool,
    data.routeB b bp final (occList b final) (data.slots b bp) = true := by
  intro b bp final
  cases b <;> cases bp <;> cases final
  exacts [data_route_ff0, data_route_ff1, data_route_ft0, data_route_ft1, data_route_tf0, data_route_tf1, data_route_tt0, data_route_tt1]

end Tile.Construction.Select.Select.BF0o



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF0o in
open Tile.Geometry in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.Data in
theorem solution :
    ∀ b bp final : Bool,
    data.routeB b bp final (occList b final) (data.slots b bp) = true :=
  @Tile.Construction.Select.Select.BF0o.data_routes_proof
end
