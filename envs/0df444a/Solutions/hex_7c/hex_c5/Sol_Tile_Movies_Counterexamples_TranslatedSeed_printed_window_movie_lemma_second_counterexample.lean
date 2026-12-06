-- Prove2me | solution 1 for Tile.Movies.Counterexamples.TranslatedSeed.printed_window_movie_lemma_second_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:24:52.987002+00:00
-- url     : https://prove2.me/submissions/98396559-44de-4859-988d-2e73dfffb9a0

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Definitions.hex_13.hex_63.Def_Tile_Movies_Counterexamples_TranslatedSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.System
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every source-facing global one-step satisfies the local threshold test at
its unique added cell. -/
theorem OneStep.exists_canAttach (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    ∃ p tile, S.CanAttach before p tile := by
  rcases h with ⟨p, tile, htile, hfree, hafter⟩
  refine ⟨p, tile, htile, hfree, ?_⟩
  apply (stable_place_iff_attachmentStrength
    before.2.2.2 before.2.2.1.nonempty hfree).mp
  rw [← hafter]
  exact after.2.2.2

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Terminal
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Source terminality is equivalent to failure of every local attachment
candidate. -/
theorem terminal_iff_no_canAttach (S : System d Label)
    (assembly : S.State) :
    S.Terminal assembly ↔
      ∀ p tile, ¬S.CanAttach assembly p tile := by
  constructor
  · intro hterminal p tile hattach
    exact hterminal (S.attachState assembly p tile hattach)
      (S.canAttach_oneStep assembly p tile hattach)
  · intro hnone after hstep
    rcases hstep.exists_canAttach S with ⟨p, tile, hattach⟩
    exact hnone p tile hattach

end System

end ATAM

end Tile



end

-- source: Tile.Movies.Counterexamples.TranslatedSeed
section

namespace Tile

namespace Movies

namespace Counterexamples

namespace TranslatedSeed

open ATAM

/-- A blank candidate receives zero attachment strength in every state. -/
theorem attachmentStrength_blank (state : system.State)
    (p : Geometry.Position 2) :
    attachmentStrength system.glue.interactionLaw state.1 p blankTile = 0 := by
  unfold attachmentStrength
  apply Finset.sum_eq_zero
  intro direction _
  unfold contribution
  cases state.1 (Geometry.Position.translate direction.step p) <;>
    simp [bondStrength, blankTile, system, gluePhysics,
      GluePhysics.interactionLaw]

/-- No inventory tile can attach to any legal state of the system. -/
theorem not_canAttach (state : system.State) (p : Geometry.Position 2)
    (tile : TileType 2 (GluePort Label)) :
    ¬system.CanAttach state p tile := by
  intro hattach
  have htile : tile = blankTile := by
    simpa [system, tileSet] using hattach.1
  subst tile
  have hzero := attachmentStrength_blank state p
  have hstrength := hattach.2.2
  change 1 ≤
    attachmentStrength system.glue.interactionLaw state.1 p blankTile at hstrength
  rw [hzero] at hstrength
  exact (Nat.not_succ_le_zero 0 hstrength).elim

/-- Every legal state is terminal because the inventory contains only the
blank tile. -/
theorem terminal (state : system.State) : system.Terminal state :=
  (system.terminal_iff_no_canAttach state).2 (not_canAttach state)

/-- Every production from the anchored seed is reflexive.  The omega case is
impossible because an omega sequence requires a genuine first attachment. -/
theorem produces_eq_seed {finish : system.State}
    (hproduces : system.Produces system.seedState finish) :
    finish = system.seedState := by
  rcases hproduces with hfinite | homega
  · change Relation.ReflTransGen system.OneStep system.seedState finish at hfinite
    induction hfinite with
    | refl => rfl
    | @tail middle last _ hstep _ =>
        exact (terminal middle last hstep).elim
  · rcases homega with ⟨run, _⟩
    exact (terminal (run.state 0) (run.state 1) (run.step 0)).elim

/-- The whole anchored seed lies on the retained shore of the first window. -/
theorem seed_on_left_shore : system.seed.support ⊆ window.shore false := by
  rw [show system.seed = rawSeed by rfl, rawSeed_support]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst p
  simp [Geometry.Window.shore, window, origin]

/-- The same anchored seed also lies on the retained shore of the translated
window. -/
theorem seed_on_translated_left_shore :
    system.seed.support ⊆ (window.translate shift).shore false := by
  rw [show system.seed = rawSeed by rfl, rawSeed_support]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst p
  simp [Geometry.Window.shore, Geometry.Window.translate, window, origin,
    shift]

/-- Global translation moves the only seed tile away from its required
anchored coordinate. -/
theorem printedSecondHybrid_origin : printedSecondHybrid origin = none := by
  change rawSeed (origin - (-shift)) = none
  apply rawSeed_of_ne
  intro heq
  have hcoord := congrFun heq 0
  simp [origin, shift] at hcoord

/-- The printed second hybrid is not producible despite the equal source
movies.  This is a theorem-level counterexample, not merely a failure of the
paper's pseudocode. -/
theorem printed_second_hybrid_not_producible :
    ¬∃ finish : system.State,
      system.Produces system.seedState finish ∧
        finish.1 = printedSecondHybrid := by
  rintro ⟨finish, hproduces, hraw⟩
  have hfinish := produces_eq_seed hproduces
  subst finish
  have horigin := congrFun hraw origin
  rw [show system.seedState.1 = rawSeed by rfl, rawSeed_origin,
    printedSecondHybrid_origin] at horigin
  contradiction

/-- The printed second conclusion of the Window Movie Lemma fails: all of its
hypotheses hold for the one-tile terminal system, yet the translated seed-side
hybrid it names is not producible from the anchored seed. -/
theorem printed_window_movie_lemma_second_counterexample_proof :
    system.PlacementRun system.seedState [] system.seedState ∧
    movieOf ([] : List system.Placement) window =
      Movies.translate (-shift)
        (movieOf ([] : List system.Placement) (window.translate shift)) ∧
    system.seed.support ⊆ window.shore false ∧
    system.seed.support ⊆ (window.translate shift).shore false ∧
    ¬∃ finish : system.State,
      system.Produces system.seedState finish ∧
        finish.1 = printedSecondHybrid :=
  ⟨seedRun, empty_movies_agree, seed_on_left_shore,
    seed_on_translated_left_shore, printed_second_hybrid_not_producible⟩

end TranslatedSeed

end Counterexamples

end Movies

end Tile



end

section
open Tile in
open Tile.Movies in
open Tile.Movies.Counterexamples in
open Tile.Movies.Counterexamples.TranslatedSeed in
open Tile.ATAM in
theorem solution :
    system.PlacementRun system.seedState [] system.seedState ∧
    movieOf ([] : List system.Placement) window =
      Movies.translate (-shift)
        (movieOf ([] : List system.Placement) (window.translate shift)) ∧
    system.seed.support ⊆ window.shore false ∧
    system.seed.support ⊆ (window.translate shift).shore false ∧
    ¬∃ finish : system.State,
      system.Produces system.seedState finish ∧
        finish.1 = printedSecondHybrid :=
  @Tile.Movies.Counterexamples.TranslatedSeed.printed_window_movie_lemma_second_counterexample_proof
end
