-- Prove2me | solution 1 for RSGPaper.QuarticEffectiveExport.generates
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:19:07.351167+00:00
-- url     : https://prove2.me/submissions/7ac0ee06-2355-436d-b764-cf722a316da0

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_8c.hex_75.Thm_RSGPaper_QuarticEffectiveExport_base_generates
import Theorems.hex_21.hex_42.Thm_RSGPaper_QuarticEffectiveGraph_shape
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Algebra.Group.Subgroup.Map

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.ColorRemovalGroup

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalRigidity
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

namespace SideAction

variable {t : ℕ}

@[ext] theorem extensionality {a b : SideAction t} (side : a.swap = b.swap)
    (labels : a.offset = b.offset) : a = b := by
  cases a
  cases b
  cases side
  cases labels
  rfl

end SideAction

section Full

open ColorRemovalRigidity

variable [Fintype U] (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
variable (zero : ∀ i, 0 ∈ S i) (distinct : Function.Injective (fun i : Fin c => (S i).card))
variable (isolated : ∀ i, IsolatedDirections (S i))
variable (period : ∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0)
variable (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)

end Full

end RSGPaper.ColorRemovalGroup

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticLiftGenerators

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

theorem generate (B : Palette U c) (S : Fin c → Finset (Pos t))
    (e : colored B × SideAction t ≃* GraphAut (graph B S)) (reads : ∀ p, (e p).val = p.2.on p.1.val)
    (base : List (Equiv.Perm U)) (sides : List (SideAction t))
    (base_generates : Subgroup.closure {g | g ∈ base} = colored B) (all_sides : ∀ a, a ∈ sides) :
    Subgroup.closure {g | g ∈ generators base sides} = GraphAut (graph B S) := by
  let H := Subgroup.closure {g | g ∈ generators base sides}
  have base_mem (g : Equiv.Perm U) (present : g ∈ base) : g ∈ colored B := by
    rw [← base_generates]
    exact Subgroup.subset_closure present
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g present
    change g ∈ generators base sides at present
    rcases List.mem_append.mp present with left | right
    · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp left
      let p : colored B × SideAction t := (⟨q,base_mem q mem⟩,1)
      have belongs := (e p).property
      rw [reads p] at belongs
      exact belongs
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp right
      let p : colored B × SideAction t := (1,a)
      have belongs := (e p).property
      rw [reads p] at belongs
      exact belongs
  · have in_base : colored B ≤ H.comap lift := by
      rw [← base_generates]
      apply (Subgroup.closure_le _).mpr
      intro g present
      change lift g ∈ H
      exact Subgroup.subset_closure (List.mem_append_left _ (List.mem_map_of_mem present))
    intro g present
    let p := e.symm ⟨g,present⟩
    have eq : g = p.2.on p.1.val := by
      rw [← reads p]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨g,present⟩).symm
    have a : lift p.1.val ∈ H := in_base p.1.property
    have b : p.2.on (1 : Equiv.Perm U) ∈ H :=
      Subgroup.subset_closure (List.mem_append_right _ (List.mem_map_of_mem (all_sides p.2)))
    rw [eq]
    have both := H.mul_mem a b
    change (1 : SideAction t).on p.1.val * p.2.on 1 ∈ H at both
    rw [← SideAction.mul_on,one_mul,mul_one] at both
    exact both

end RSGPaper.QuarticLiftGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticGeneratorEmit

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticProfileKernel
open QuarticRootAction
open QuarticProfileMatrix
open QuarticEffectiveSteps
open QuarticLabelAction
open ColorRemovalAction
open RSGRecognition
open EIGLinearSystem
open EIGSiteChecks

variable {d r : ℕ}

theorem mem_sideActions (t : ℕ) (a : ColorRemovalGroup.SideAction t) : a ∈ sideActions t := by
  apply List.mem_flatMap.mpr
  refine ⟨a.swap,by cases a.swap <;> decide,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a.offset false,mem_cubes _ _,?_⟩
  apply List.mem_map.mpr
  refine ⟨a.offset true,mem_cubes _ _,?_⟩
  apply ColorRemovalGroup.SideAction.extensionality
  · rfl
  · funext s
    cases s <;> rfl

end RSGPaper.QuarticGeneratorEmit

end

section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition
open QuarticEffectiveGraph
open QuarticGraphReduction
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps
open QuarticEffectiveSteps
open QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout
open QuarticLabelAction
open ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}

theorem generates_proved (clauses : List (Clause side)) (labels fuel : Word)
    (labelWidth : labels.length = 2^labelDimension side) (width : fuel.length = TableWidth side) :
    Subgroup.closure {g | g ∈ generators clauses fuel width} = GraphAut (graph labels clauses) := by
  obtain ⟨_,_,_,⟨action,reads⟩,_,_⟩ := shape labels clauses labelWidth
  exact QuarticLiftGenerators.generate (palette clauses) (plants labels clauses) action reads _ _
    (base_generates clauses fuel width) (QuarticGeneratorEmit.mem_sideActions _)

end RSGPaper.QuarticEffectiveExport

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (labels fuel : RSGRecognition.Word),
  List.length labels = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    ∀ (width : List.length fuel = RSGPaper.QuarticEffectiveExport.TableWidth side),
      Subgroup.closure
          {g : Equiv.Perm (RSGPaper.QuarticEffectiveExport.U side) |
            g ∈ RSGPaper.QuarticEffectiveExport.generators clauses fuel width} =
        RSGRecognition.GraphAut (RSGPaper.QuarticEffectiveGraph.graph labels clauses) := by
  exact RSGPaper.QuarticEffectiveExport.generates_proved
#print axioms solution
