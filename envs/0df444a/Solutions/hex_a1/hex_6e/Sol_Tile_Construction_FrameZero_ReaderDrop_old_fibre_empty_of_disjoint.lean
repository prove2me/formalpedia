-- Prove2me | solution 1 for Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:34:35.227812+00:00
-- url     : https://prove2.me/submissions/4f673eea-e6f7-404d-b683-d914c62e1c01

import Definitions.hex_a5.hex_28.Def_Tile_Construction_FrameZero_Base_grp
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Std.Data.String.ToNat

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- The executable totalization is exactly the successful source call. -/
theorem writer_output_eq (bits : List Bool) (ox y : Int) (launch : String) :
    writer bits ox y launch = some (writerOutput bits ox y launch) := by
  obtain ⟨out, h⟩ := writer_some bits ox y launch
  simp [writerOutput, h]

/-- Exact old source call equation; no caller-supplied success assumption. -/
theorem old_writer_eq : writer Tile.Construction.FrameZero.Words.oldWord
    (sourceOrigin Tile.Construction.FrameZero.Words.oldWord) 0
        (Tile.Construction.Labels.DRPString.oldLaunch false) = some oldTiles :=
  writer_output_eq _ _ _ _

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_old_stock (t : PhysicalTile 3 String) :
    t ∈ oldFamily.stock ↔ ∃ q, (q,t) ∈ oldTiles := mem_occurrence_stock _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

theorem relabel7_clean (query : String) (e : Direction 3)
    (hprefix : ∀ g, prefixLabel "DRP7" g ≠ query)
    (launch : String) (hlaunch : launch ≠ query) (t : TileAt) :
    clean query e (relabel7 launch t) := by
  intro he
  change (t.2 e).map (fun l => if l = launch then l else prefixLabel "DRP7" l) =
    some query at he
  cases hx : t.2 e with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · exact hlaunch (hg ▸ he)
    · exact hprefix g he

theorem shearStep_clean (query : String) (e : Direction 3)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query) (y : Int)
    (previous : Option TileAt) (rev : List TileAt) (t : TileAt)
    (out : List TileAt) (hr : cleanList query e rev) (ht : clean query e t)
    (ho : shearStep y previous rev t = some out) : cleanList query e out := by
  have hb (g : String) (k : Nat) : some (bridgeLabel g k) ≠ some query := by
    simpa only [ne_eq, Option.some.injEq] using hbridge g k
  have hi (P Q : Prop) [Decidable P] [Decidable Q] (g : String) (n m : Nat) :
      (if P then some (bridgeLabel g n) else
       if Q then some (bridgeLabel g m) else none) ≠ some query := by
    split_ifs <;> first | exact hb _ _ | simp
  cases previous with
  | none =>
    simp only [shearStep, Option.some.injEq] at ho
    subst out
    simpa [cleanList, clean] using And.intro ht hr
  | some old =>
    cases rev with
    | nil =>
      simp only [shearStep, Option.some.injEq] at ho
      subst out
      simpa [cleanList, clean] using ht
    | cons a rest =>
      dsimp only [shearStep] at ho
      split at ho
      · cases ho
        simpa [cleanList, clean] using And.intro ht hr
      · split at ho
        · contradiction
        · rename_i g hg
          split at ho
          · contradiction
          · split at ho
            · contradiction
            · cases ho
              simp only [cleanList, List.mem_cons, List.mem_append,
                List.mem_reverse, List.mem_map, forall_eq_or_imp,
                forall_exists_index, and_imp]
              constructor
              · simp only [clean, withFace]
                split_ifs <;> first | exact hb _ _ | exact ht | simp
              · intro u hu
                rcases hu with ⟨j, hj, rfl⟩ | rfl | hu
                · exact hi _ _ g _ _
                · simp only [clean, withFace]
                  split_ifs
                  · exact hb _ _
                  · exact hr a (by simp)
                · exact hr u (by simp [hu])

theorem shearAux_clean (query : String) (e : Direction 3)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query) (y : Int) (ts : List TileAt)
    (previous : Option TileAt) (rev out : List TileAt)
    (ht : cleanList query e ts) (hr : cleanList query e rev)
    (ho : shearAux y previous rev ts = some out) : cleanList query e out := by
  induction ts generalizing previous rev out with
  | nil =>
    simp only [shearAux, Option.some.injEq] at ho
    subst out
    simpa [cleanList] using hr
  | cons t ts ih =>
    simp only [shearAux] at ho
    cases hs : shearStep y previous rev t with
    | none => simp [hs] at ho
    | some next =>
      simp only [hs, Option.bind_some] at ho
      exact ih (some t) next out
        (fun u hu => ht u (by simp [hu]))
        (shearStep_clean query e hbridge y previous rev t next hr (ht t (by simp)) hs) ho

/-- Generic writer exclusion follows relabelling and shear without reducing
any concrete word or executable output. This exposes the source invariant for
namespace-disjoint consumers beyond the selected reader inputs. -/
theorem writer_no_label_of_disjoint (query : String) (e : Direction 3)
    (bits : List Bool) (ox y : Int) (launch : String) (out : List TileAt)
    (hprefix : ∀ g, prefixLabel "DRP7" g ≠ query)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query)
    (hlaunch : launch ≠ query) (hw : writer bits ox y launch = some out) :
    ∀ a ∈ out, a.2 e ≠ some query := by
  have hc : cleanList query e ((passTiles bits ox y launch).map (relabel7 launch)) := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    exact relabel7_clean query e hprefix launch hlaunch u
  simp only [writer, shear] at hw
  exact shearAux_clean query e hbridge y _ none [] out hc (by simp [cleanList]) hw

/-- The old source writer excludes any query outside its relabel, bridge,
and preserved-launch grammar. No source-list evaluation is required. -/
theorem old_fibre_empty_of_disjoint_proof (query : String) (e : Direction 3)
    (hprefix : ∀ g, prefixLabel "DRP7" g ≠ query)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query)
    (hlaunch : Tile.Construction.Labels.DRPString.oldLaunch false ≠ query) :
    Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some query) = ∅ := by
  have h := writer_no_label_of_disjoint query e Tile.Construction.FrameZero.Words.oldWord
    (Tile.Construction.FrameZero.Drop.sourceOrigin Tile.Construction.FrameZero.Words.oldWord) 0
    (Tile.Construction.Labels.DRPString.oldLaunch false) Tile.Construction.FrameZero.Drop.oldTiles
    hprefix hbridge hlaunch Tile.Construction.FrameZero.Drop.old_writer_eq
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_old_stock t).mp hs
  exact h (q, t) hq hf

end Tile.Construction.FrameZero.ReaderDrop



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.FrameZero in
open Tile.Construction.FrameZero.ReaderDrop in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.ReaderRoute in
theorem solution :
    ∀ (query : String) (e : Direction 3)
    (hprefix : ∀ g, prefixLabel "DRP7" g ≠ query)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query)
    (hlaunch : Tile.Construction.Labels.DRPString.oldLaunch false ≠ query),
    Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some query) = ∅ :=
  @Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint_proof
end
