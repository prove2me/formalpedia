-- Prove2me | solution 1 for Tile.Movies.seededBondWindowMovieLemma
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:23:38.836974+00:00
-- url     : https://prove2.me/submissions/953ab592-2415-4f4e-a5b9-4ece620b3d6f

import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_6c.hex_0a.Def_Tile_Movies_OmegaExample

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Assembly.Configuration
section

namespace Tile

namespace Configuration

/-- Pointwise extension is antisymmetric. -/
theorem IsSubconfiguration.antisymm {ι α : Type*}
    {a b : Configuration ι α}
    (hab : IsSubconfiguration a b) (hba : IsSubconfiguration b a) :
    a = b := by
  funext p
  cases ha : a p with
  | none =>
      cases hb : b p with
      | none => rfl
      | some value =>
          have := hba p value hb
          rw [ha] at this
          contradiction
  | some value =>
      exact (hab p value ha).symm

end Configuration

end Tile



end

-- source: Tile.Assembly.Omega
section

namespace Tile

namespace Configuration

namespace OmegaChain

variable {location payload : Type*}

/-- The limit is the least common extension of all stages. -/
theorem limit_least (chain : OmegaChain location payload)
    {upper : Configuration location payload}
    (hupper : ∀ n, IsSubconfiguration (chain.state n) upper) :
    IsSubconfiguration chain.limit upper := by
  intro p value hvalue
  rcases (chain.limit_eq_some_iff p value).mp hvalue with ⟨n, hn⟩
  exact hupper n p value hn

end OmegaChain

end Configuration

end Tile



end

-- source: Tile.ATAM.Sequence
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace OmegaSequence

end OmegaSequence

theorem FiniteProduces.toProduces (S : System d Label) {before after : S.State}
    (h : S.FiniteProduces before after) : S.Produces before after :=
  Or.inl h

theorem OmegaProduces.toProduces (S : System d Label) {before after : S.State}
    (h : S.OmegaProduces before after) : S.Produces before after :=
  Or.inr h

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.FiniteRun
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PlacementRun

/-- Forget explicit placement labels to recover ordinary finite production. -/
theorem toFiniteProduces (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    S.FiniteProduces before finish := by
  induction run with
  | nil => exact Relation.ReflTransGen.refl
  | @cons before finish placement rest enabled tail ih =>
      exact (Relation.ReflTransGen.single
        (S.canAttach_oneStep before placement.position placement.tile enabled)).trans ih

end PlacementRun

end System

end ATAM

end Tile



end

-- source: Tile.Movies.Event
section

namespace Tile

namespace Movies

open ATAM

variable {d : ℕ} {Label : Type*}

namespace Event

@[simp]
theorem translate_zero (event : Event d Label) :
    event.translate 0 = event := by
  ext <;> simp [translate, Geometry.Position.translate]

end Event

namespace Batch

end Batch

end Movies

end Tile



end

-- source: Tile.ATAM.FiniteBlockChain
section

namespace Tile

namespace ATAM

namespace System

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace FiniteBlockChain

variable {S : System d Label} {initial : S.State}

/-- Cumulative placement count is monotone in the block index. -/
theorem emittedCount_mono (chain : FiniteBlockChain S initial) :
    Monotone chain.emittedCount := by
  intro m n h
  exact (chain.placementsBefore_mono h).length_le

/-- Every block boundary occurs exactly at the compressed time equal to its
cumulative genuine-placement count. -/
theorem compressedRun_state_emittedCount
    (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (n : ℕ) :
    (chain.compressedRun hunbounded).state (chain.emittedCount n) =
      chain.boundary n := by
  apply placementRun_finish_unique S
    (chain.compressedState_isRun hunbounded (chain.emittedCount n))
  have hp : chain.compressedPlacements hunbounded (chain.emittedCount n) =
      chain.placementsBefore n := by
    rw [chain.compressedPlacements_eq_take hunbounded (Nat.le_refl _)]
    simp [emittedCount]
  rw [hp]
  exact chain.placementsBefore_isRun n

/-- Every compressed state is a prefix of some finite block boundary. -/
theorem compressedRun_state_le_some_boundary
    (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    ∃ n, Configuration.IsSubconfiguration
      ((chain.compressedRun hunbounded).state k).1
      (chain.boundary n).1 := by
  let n := chain.coverIndex hunbounded k
  rcases placementRun_splitAt S (chain.placementsBefore_isRun n) k with
    ⟨middle, hleading, htrailing⟩
  have hmiddle : middle = chain.compressedState hunbounded k := by
    apply placementRun_finish_unique S
    · exact hleading
    · exact chain.compressedState_isRun hunbounded k
  subst middle
  exact ⟨n, htrailing.isSubconfiguration S⟩

/-- The strict compressed omega run has exactly the pointwise union of the
finite block boundaries. -/
theorem compressedRun_limitRaw (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) :
    (chain.compressedRun hunbounded).limitRaw S = chain.limitRaw := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply (chain.compressedRun hunbounded).toOmegaChain S |>.limit_least
    intro k
    rcases chain.compressedRun_state_le_some_boundary hunbounded k with
      ⟨n, hstate⟩
    exact hstate.trans (chain.toOmegaChain.stage_le_limit n)
  · apply chain.toOmegaChain.limit_least
    intro n
    change Configuration.IsSubconfiguration (chain.boundary n).1
      ((chain.compressedRun hunbounded).limitRaw S)
    rw [← chain.compressedRun_state_emittedCount hunbounded n]
    exact (chain.compressedRun hunbounded).stage_le_limitRaw S
      (chain.emittedCount n)

theorem monotone_nat_eventually_constant_of_bounded
    (f : ℕ → ℕ) (hmono : Monotone f) (bound : ℕ)
    (hbound : ∀ n, f n < bound) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  induction bound with
  | zero => exact (Nat.not_lt_zero _ (hbound 0)).elim
  | succ bound ih =>
      by_cases htop : ∃ N, f N = bound
      · rcases htop with ⟨N, hN⟩
        refine ⟨N, ?_⟩
        intro n hn
        apply Nat.le_antisymm
        · calc
            f n ≤ bound := Nat.lt_succ_iff.mp (hbound n)
            _ = f N := hN.symm
        · exact hmono hn
      · have hsmaller : ∀ n, f n < bound := by
          intro n
          have hle : f n ≤ bound := Nat.lt_succ_iff.mp (hbound n)
          have hne : f n ≠ bound := fun heq => htop ⟨n, heq⟩
          omega
        exact ih hsmaller

/-- If the flattened placement count is bounded, all boundary states are
eventually equal.  Empty blocks after the stabilization index are genuine
reflexive productions, not hidden omega stutters. -/
theorem boundary_eventually_constant_of_not_unbounded
    (chain : FiniteBlockChain S initial)
    (hbounded : ¬chain.UnboundedPlacements) :
    ∃ N, ∀ n, N ≤ n → chain.boundary n = chain.boundary N := by
  classical
  rw [UnboundedPlacements] at hbounded
  push Not at hbounded
  rcases hbounded with ⟨bound, hbound⟩
  rcases monotone_nat_eventually_constant_of_bounded chain.emittedCount
      chain.emittedCount_mono bound hbound with ⟨N, hcount⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hprefix := chain.placementsBefore_mono hn
  have hlists : chain.placementsBefore N = chain.placementsBefore n :=
    hprefix.eq_of_length (by
      change chain.emittedCount N = chain.emittedCount n
      exact (hcount n hn).symm)
  apply (placementRun_finish_unique S
    (chain.placementsBefore_isRun N) ?_).symm
  rw [hlists]
  exact chain.placementsBefore_isRun n

/-- In the bounded branch, one finite boundary is the exact pointwise union
of the whole block chain. -/
theorem exists_finite_limit_of_not_unbounded
    (chain : FiniteBlockChain S initial)
    (hbounded : ¬chain.UnboundedPlacements) :
    ∃ N, S.FiniteProduces initial (chain.boundary N) ∧
      (chain.boundary N).1 = chain.limitRaw := by
  rcases chain.boundary_eventually_constant_of_not_unbounded hbounded with
    ⟨N, hstable⟩
  refine ⟨N, (chain.placementsBefore_isRun N).toFiniteProduces S, ?_⟩
  apply Configuration.IsSubconfiguration.antisymm
  · exact chain.toOmegaChain.stage_le_limit N
  · apply chain.toOmegaChain.limit_least
    intro n
    rcases le_total n N with hn | hn
    · exact chain.toOmegaChain.mono hn
    · change Configuration.IsSubconfiguration (chain.boundary n).1
        (chain.boundary N).1
      rw [hstable n hn]
      exact Configuration.isSubconfiguration_refl _

/-- A finite block chain has either a finitely produced stabilized union or a
strict `Nat`-indexed omega run with that same union.  The alternatives are
classified by the cumulative number of actual one-tile placements, not by
the number of source blocks. -/
theorem finite_or_strictOmega_limit
    (chain : FiniteBlockChain S initial) :
    (∃ N, S.FiniteProduces initial (chain.boundary N) ∧
      (chain.boundary N).1 = chain.limitRaw) ∨
      (∃ run : S.OmegaSequence initial,
        run.limitRaw S = chain.limitRaw) := by
  classical
  by_cases hunbounded : chain.UnboundedPlacements
  · exact Or.inr ⟨chain.compressedRun hunbounded,
      chain.compressedRun_limitRaw hunbounded⟩
  · exact Or.inl (chain.exists_finite_limit_of_not_unbounded hunbounded)

/-- Paper-facing consequence: the immutable union of any finite production
block chain is a legal finite-or-omega production result of its initial
state. -/
theorem exists_produces_limit (chain : FiniteBlockChain S initial) :
    ∃ finish : S.State,
      S.Produces initial finish ∧ finish.1 = chain.limitRaw := by
  rcases chain.finite_or_strictOmega_limit with hfinite | homega
  · rcases hfinite with ⟨N, hproduce, hlimit⟩
    exact ⟨chain.boundary N, hproduce.toProduces S, hlimit⟩
  · rcases homega with ⟨run, hlimit⟩
    refine ⟨run.limitState S, ?_, ?_⟩
    · exact (show S.OmegaProduces initial (run.limitState S) from
        ⟨run, rfl⟩).toProduces S
    · exact hlimit

end FiniteBlockChain

end

end System

end ATAM

end Tile



end

-- source: Tile.Movies.BondTrace
section

namespace Tile

namespace Movies

open ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
/-- The movie-internal mate test is covariant under simultaneous translation
of every event.  This is the coordinate-free content behind comparing two
drawn copies of the same window movie. -/
@[simp]
theorem hasMateEvent_translate_iff (glue : GluePhysics Label)
    (v : Geometry.Position d) (movie : List (Batch d Label))
    (event : Event d Label) :
    HasMateEvent glue (Movies.translate v movie) (event.translate v) ↔
      HasMateEvent glue movie event := by
  constructor
  · rintro ⟨hstrength, translatedBatch, htranslatedBatch,
      translatedMate, htranslatedMate, hsource, hdirection, hlabel⟩
    unfold Movies.translate at htranslatedBatch
    rcases List.mem_map.mp htranslatedBatch with
      ⟨batch, hbatch, rfl⟩
    rw [Batch.translate_events] at htranslatedMate
    rcases List.mem_map.mp htranslatedMate with
      ⟨mateEvent, hmateEvent, rfl⟩
    refine ⟨hstrength, batch, hbatch, mateEvent, hmateEvent, ?_, ?_, ?_⟩
    · have hsource' : Geometry.Position.translate v mateEvent.source =
          Geometry.Position.translate v event.face.neighbor := by
        calc
          Geometry.Position.translate v mateEvent.source =
              (event.translate v).face.neighbor := hsource
          _ = Geometry.Position.translate v event.face.neighbor := by
            rw [Event.face_translate, Geometry.Face.translate_neighbor]
      have h := congrArg (Geometry.Position.translate (-v)) hsource'
      simpa using h
    · simpa using hdirection
    · simpa using hlabel
  · rintro ⟨hstrength, batch, hbatch, mateEvent, hmateEvent,
      hsource, hdirection, hlabel⟩
    refine ⟨hstrength, batch.translate v, ?_, mateEvent.translate v, ?_,
      ?_, ?_, ?_⟩
    · unfold Movies.translate
      exact List.mem_map.mpr ⟨batch, hbatch, rfl⟩
    · rw [Batch.translate_events]
      exact List.mem_map.mpr ⟨mateEvent, hmateEvent, rfl⟩
    · calc
        (mateEvent.translate v).source =
            Geometry.Position.translate v mateEvent.source := rfl
        _ = Geometry.Position.translate v event.face.neighbor :=
          congrArg (Geometry.Position.translate v) hsource
        _ = (event.translate v).face.neighbor := by
          rw [Event.face_translate, Geometry.Face.translate_neighbor]
    · simpa using hdirection
    · simpa using hlabel

end Movies

end Tile



end

-- source: Tile.Movies.BondGeneral
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Eventual bonding of an event is monotone in the observed assembly. -/
theorem eventuallyBonded_mono (glue : GluePhysics Label)
    {small large : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    {event : Event d Label} (hbonded : EventuallyBonded glue small event) :
    EventuallyBonded glue large event := by
  rw [eventuallyBonded_iff] at hbonded ⊢
  refine ⟨hbonded.1.mono hsub, ?_⟩
  have hport := hbonded.2
  cases hsource : small event.source with
  | none => simp [hsource] at hport
  | some tile =>
      simp only [hsource] at hport
      rw [hsub event.source tile hsource]
      exact hport

/-- Filtering against a smaller assembly sees only events that also survive
filtering against a larger one. -/
theorem bondedEvents_eq_filter_of_mono (glue : GluePhysics Label)
    {small large : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    (batch : Batch d Label) :
    bondedEvents glue small batch =
      (bondedEvents glue large batch).filter (eventuallyBondedB glue small) := by
  unfold bondedEvents
  rw [List.filter_filter]
  apply List.filter_congr
  intro event _
  by_cases hsmall : eventuallyBondedB glue small event = true
  · have hlarge : eventuallyBondedB glue large event = true :=
      eventuallyBonded_mono glue hsub (event := event) hsmall
    simp [hsmall, hlarge]
  · simp [hsmall]

/-- Batch form of `bondedEvents_eq_filter_of_mono`. -/
theorem bondedBatch_bind_of_mono (glue : GluePhysics Label)
    {small large : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    (batch : Batch d Label) :
    (bondedBatch glue large batch).bind (bondedBatch glue small) =
      bondedBatch glue small batch := by
  have hevents := bondedEvents_eq_filter_of_mono glue hsub batch
  rw [bondedBatch_eq glue large]
  by_cases hlarge : (bondedEvents glue large batch).isEmpty = true
  · have hsmall : (bondedEvents glue small batch).isEmpty = true := by
      rw [hevents]
      rw [List.isEmpty_iff] at hlarge ⊢
      simp [hlarge]
    rw [if_pos hlarge, bondedBatch_eq glue small, if_pos hsmall]
    rfl
  · rw [if_neg hlarge]
    show bondedBatch glue small ⟨batch.position, bondedEvents glue large batch⟩ =
      bondedBatch glue small batch
    rw [bondedBatch_eq glue small, bondedBatch_eq glue small]
    have hinner : bondedEvents glue small
        ⟨batch.position, bondedEvents glue large batch⟩ =
          bondedEvents glue small batch := by
      rw [hevents]
      rfl
    simp only [hinner]

/-- Filtering first against a later assembly and then against an earlier one
is the same as filtering against the earlier one. -/
theorem bondTrace_bondTrace_of_mono (glue : GluePhysics Label)
    {small large : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    (movie : List (Batch d Label)) :
    bondTrace glue small (bondTrace glue large movie) =
      bondTrace glue small movie := by
  unfold bondTrace
  rw [List.filterMap_filterMap]
  congr 1
  funext batch
  exact bondedBatch_bind_of_mono glue hsub batch

/-- An eventually bonded event of a movie survives in its bond trace. -/
theorem exists_mem_bondTrace_of_bonded (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) {movie : List (Batch d Label)}
    {batch : Batch d Label} (hbatch : batch ∈ movie)
    {event : Event d Label} (hevent : event ∈ batch.events)
    (hbonded : EventuallyBonded glue final event) :
    ∃ filtered ∈ bondTrace glue final movie, event ∈ filtered.events := by
  have hmem : event ∈ bondedEvents glue final batch :=
    List.mem_filter.mpr ⟨hevent, hbonded⟩
  have hne : ¬ (bondedEvents glue final batch).isEmpty = true := by
    intro hempty
    rw [List.isEmpty_iff] at hempty
    rw [hempty] at hmem
    simp at hmem
  refine ⟨⟨batch.position, bondedEvents glue final batch⟩, ?_, hmem⟩
  unfold bondTrace
  rw [List.mem_filterMap]
  refine ⟨batch, hbatch, ?_⟩
  rw [bondedBatch_eq, if_neg hne]

/-- Every event of a bond trace comes from an eventually bonded event of the
unfiltered movie. -/
theorem exists_mem_of_mem_bondTrace (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) {movie : List (Batch d Label)}
    {filtered : Batch d Label} (hfiltered : filtered ∈ bondTrace glue final movie)
    {event : Event d Label} (hevent : event ∈ filtered.events) :
    ∃ batch ∈ movie, event ∈ batch.events ∧
      EventuallyBonded glue final event := by
  unfold bondTrace at hfiltered
  rcases List.mem_filterMap.mp hfiltered with ⟨batch, hbatch, hsome⟩
  rw [bondedBatch_eq] at hsome
  by_cases hempty : (bondedEvents glue final batch).isEmpty = true
  · rw [if_pos hempty] at hsome
    cases hsome
  · rw [if_neg hempty] at hsome
    cases hsome
    have hmem := List.mem_filter.mp hevent
    exact ⟨batch, hbatch, hmem.1, hmem.2⟩

theorem movieOf_append {S : System d Label} (first second : List S.Placement)
    (window : Geometry.Window d) :
    movieOf (first ++ second) window =
      movieOf first window ++ movieOf second window := by
  simp [movieOf, List.filterMap_append]

theorem bondTrace_append (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label))
    (first second : List (Batch d Label)) :
    bondTrace glue final (first ++ second) =
      bondTrace glue final first ++ bondTrace glue final second := by
  simp [bondTrace, List.filterMap_append]

omit [DecidableEq Label] in
theorem translate_append (v : Geometry.Position d)
    (first second : List (Batch d Label)) :
    translate v (first ++ second) = translate v first ++ translate v second := by
  simp [translate, List.map_append]

namespace StepFamily

variable {α : Type*} {P : ℕ → List α}

end StepFamily

omit [DecidableEq Label] in
/-- Prefix agreement is symmetric after reversing the translation. -/
theorem PrefixAgree.symm {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hagree : PrefixAgree left right v) :
    PrefixAgree right left (-v) := by
  intro candidate
  have h := hagree (translate (-v) candidate)
  rw [translate_neg_left] at h
  exact h.symm

omit [DecidableEq Label] in
theorem syncPairs_succ_lower {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hleft : StepFamily left)
    (hright : StepFamily right) (hagree : PrefixAgree left right v) (n : ℕ) :
    (syncPairs hleft hright hagree n).1.1 + 1 ≤
        (syncPairs hleft hright hagree (n + 1)).1.1 ∧
      (syncPairs hleft hright hagree n).1.2 + 1 ≤
        (syncPairs hleft hright hagree (n + 1)).1.2 :=
  Classical.choose_spec
    (exists_next_syncPair hleft hright hagree (syncPairs hleft hright hagree n))

omit [DecidableEq Label] in
theorem syncPairs_lower {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hleft : StepFamily left)
    (hright : StepFamily right) (hagree : PrefixAgree left right v) (n : ℕ) :
    n ≤ (syncPairs hleft hright hagree n).1.1 ∧
      n ≤ (syncPairs hleft hright hagree n).1.2 := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
      have h := syncPairs_succ_lower hleft hright hagree n
      exact ⟨(Nat.succ_le_succ ih.1).trans h.1,
        (Nat.succ_le_succ ih.2).trans h.2⟩

namespace StagedHistory

variable {S : System d Label} (history : StagedHistory S)

theorem seed_le_state (n : ℕ) :
    Configuration.IsSubconfiguration S.seed (history.state n).1 :=
  (history.run n).isSubconfiguration S

theorem state_le_limitRaw (n : ℕ) :
    Configuration.IsSubconfiguration (history.state n).1 history.limitRaw :=
  history.toOmegaChain.stage_le_limit n

theorem limitRaw_eq_some_iff (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    history.limitRaw p = some tile ↔ ∃ n, (history.state n).1 p = some tile :=
  history.toOmegaChain.limit_eq_some_iff p tile

theorem bondPrefix_stepFamily (window : Geometry.Window d) :
    StepFamily (history.bondPrefix window) := by
  constructor
  · simp [bondPrefix, history.placements_zero, movieOf, bondTrace]
  · intro n
    obtain ⟨next, hnext⟩ := history.placements_succ n
    refine ⟨next.bind fun placement =>
      (nonemptyBatchOf window placement.position placement.tile).bind
        (bondedBatch S.glue history.limitRaw), ?_⟩
    unfold bondPrefix
    rw [hnext, movieOf_append, bondTrace_append]
    congr 1
    cases next with
    | none => rfl
    | some placement =>
        show bondTrace S.glue history.limitRaw (movieOf [placement] window) =
          ((nonemptyBatchOf window placement.position placement.tile).bind
            (bondedBatch S.glue history.limitRaw)).toList
        cases hbatch : nonemptyBatchOf window placement.position
            placement.tile with
        | none => simp [movieOf, bondTrace, hbatch]
        | some batch =>
            cases hbonded : bondedBatch S.glue history.limitRaw batch with
            | none => simp [movieOf, bondTrace, hbatch, hbonded]
            | some filtered => simp [movieOf, bondTrace, hbatch, hbonded]

end StagedHistory

/-- Cofinal stage hybrids of two histories have the hybrid of the two complete
results as their union. -/
theorem chain_limit_eq_hybridRaw_of_cofinal {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (chain : Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)))
    (leftIndex rightIndex : ℕ → ℕ)
    (hraw : ∀ n, chain.state n =
      hybridRaw window translation (left.state (leftIndex n)).1
        (right.state (rightIndex n)).1)
    (hleftCofinal : ∀ k, ∃ n, k ≤ leftIndex n)
    (hrightCofinal : ∀ k, ∃ n, k ≤ rightIndex n) :
    chain.limit = hybridRaw window translation left.limitRaw right.limitRaw := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply chain.limit_least
    intro n p tile htile
    rw [hraw n] at htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile ⊢
        exact left.state_le_limitRaw (leftIndex n) p tile htile
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile ⊢
        exact right.state_le_limitRaw (rightIndex n)
          (p - (-translation)) tile htile
  · intro p tile htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile
        rcases (left.limitRaw_eq_some_iff p tile).mp htile with ⟨k, hk⟩
        rcases hleftCofinal k with ⟨n, hn⟩
        apply chain.stage_le_limit n p tile
        rw [hraw n, hybridRaw_of_false _ _ _ _ hside]
        exact left.state_mono hn p tile hk
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile
        rcases (right.limitRaw_eq_some_iff (p - (-translation)) tile).mp
            htile with ⟨k, hk⟩
        rcases hrightCofinal k with ⟨n, hn⟩
        apply chain.stage_le_limit n p tile
        rw [hraw n, hybridRaw_of_true _ _ _ _ hside]
        exact right.state_mono hn (p - (-translation)) tile hk

/-- A cofinal schedule of finite splice blocks produces the hybrid of the two
complete results, as a finite or strict omega production. -/
theorem produces_hybrid_of_schedule {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (leftIndex rightIndex : ℕ → ℕ)
    (hzero : leftIndex 0 = 0 ∧ rightIndex 0 = 0)
    (hleftCofinal : ∀ k, ∃ n, k ≤ leftIndex n)
    (hrightCofinal : ∀ k, ∃ n, k ≤ rightIndex n)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hstep : ∀ n {hybrid : S.State},
      hybrid.1 = hybridRaw window translation (left.state (leftIndex n)).1
        (right.state (rightIndex n)).1 →
      ∃ finish : S.State, S.FiniteProduces hybrid finish ∧
        finish.1 = hybridRaw window translation
          (left.state (leftIndex (n + 1))).1
          (right.state (rightIndex (n + 1))).1) :
    ∃ finish : S.State, S.Produces S.seedState finish ∧
      finish.1 = hybridRaw window translation left.limitRaw right.limitRaw := by
  let cursor := scheduleCursor left right window translation leftIndex
    rightIndex hzero hseedLeft hseedRight hstep
  let chain : S.FiniteBlockChain S.seedState :=
    { boundary := fun n => (cursor n).1
      boundary_zero := rfl
      block := fun n =>
        (Classical.choose_spec (hstep n (cursor n).2)).1 }
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact chain_limit_eq_hybridRaw_of_cofinal left right window translation
    chain.toOmegaChain leftIndex rightIndex (fun n => (cursor n).2)
    hleftCofinal hrightCofinal

/-- The synchronized scheduler, parametrized by its finite splice step: if
every pair of synchronized stages (equal bond-submovie prefixes) can be
joined by a finite splice block, the hybrid of the two complete results is
produced.  The clearance form (`stagedBondWindowSplice`) and the seeded form
(`SeededBondGeneral`) supply different steps. -/
theorem stagedSplice_of_sync {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hagree : BondPrefixesAgree left right window
      (window.translate translation) translation)
    (hstep : ∀ {i j i' j' : ℕ}, i ≤ i' → j ≤ j' →
      left.bondPrefix window i = translate (-translation)
        (right.bondPrefix (window.translate translation) j) →
      left.bondPrefix window i' = translate (-translation)
        (right.bondPrefix (window.translate translation) j') →
      ∀ {hybrid : S.State},
        hybrid.1 = hybridRaw window translation (left.state i).1
          (right.state j).1 →
        ∃ finish : S.State, S.FiniteProduces hybrid finish ∧
          finish.1 = hybridRaw window translation (left.state i').1
            (right.state j').1) :
    ∃ finish : S.State, S.Produces S.seedState finish ∧
      finish.1 = hybridRaw window translation left.limitRaw right.limitRaw := by
  have hleftFamily := left.bondPrefix_stepFamily window
  have hrightFamily := right.bondPrefix_stepFamily (window.translate translation)
  let pairs := syncPairs hleftFamily hrightFamily hagree
  have hsync : ∀ n, left.bondPrefix window (pairs n).1.1 =
      translate (-translation)
        (right.bondPrefix (window.translate translation) (pairs n).1.2) := by
    intro n
    rw [(pairs n).2, translate_neg]
  apply produces_hybrid_of_schedule left right window translation
    (fun n => (pairs n).1.1) (fun n => (pairs n).1.2) ⟨rfl, rfl⟩
    (fun k => ⟨k, (syncPairs_lower hleftFamily hrightFamily hagree k).1⟩)
    (fun k => ⟨k, (syncPairs_lower hleftFamily hrightFamily hagree k).2⟩)
    hseedLeft hseedRight
  intro n hybrid hhybrid
  have hlower := syncPairs_succ_lower hleftFamily hrightFamily hagree n
  exact hstep ((Nat.le_succ _).trans hlower.1) ((Nat.le_succ _).trans hlower.2)
    (hsync n) (hsync (n + 1)) hhybrid

/-- The staged result of a finite run is its final assembly. -/
theorem StagedHistory.ofFinite_limitRaw {S : System d Label} {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final) :
    (StagedHistory.ofFinite run).limitRaw = final.1 := by
  let history := StagedHistory.ofFinite run
  have hlast : history.state placements.length = final := by
    have hrun := history.run placements.length
    change S.PlacementRun S.seedState (placements.take placements.length) _
      at hrun
    rw [List.take_length] at hrun
    exact System.PlacementRun.final_unique S hrun run
  apply Configuration.IsSubconfiguration.antisymm
  · apply history.toOmegaChain.limit_least
    intro n
    change Configuration.IsSubconfiguration (history.state n).1 final.1
    have hrun := run
    rw [← List.take_append_drop n placements] at hrun
    obtain ⟨middle, hfirst, hsecond⟩ :=
      System.PlacementRun.splitAppend S _ _ hrun
    have hmiddle : middle = history.state n :=
      System.PlacementRun.final_unique S hfirst (history.run n)
    subst hmiddle
    exact hsecond.isSubconfiguration S
  · have hle := history.state_le_limitRaw placements.length
    rw [hlast] at hle
    exact hle

@[simp]
theorem SeededSource.staged_limitRaw {S : System d Label}
    (source : SeededSource S) :
    source.staged.limitRaw = source.resultRaw S := by
  cases source with
  | finite final placements run => exact StagedHistory.ofFinite_limitRaw run
  | omega run => rfl

omit [DecidableEq Label] in
/-- Translating a batched movie by zero changes nothing. -/
theorem translate_zero_movie (movie : List (Batch d Label)) :
    translate 0 movie = movie := by
  have hbatch : (Batch.translate (0 : Geometry.Position d) :
      Batch d Label → Batch d Label) = id := by
    funext batch
    apply Batch.ext
    · simp [Batch.translate, Geometry.Position.translate]
    · show List.map (Event.translate 0) batch.events = batch.events
      generalize batch.events = events
      induction events with
      | nil => rfl
      | cons event rest ih => simp [ih]
  simp [translate, hbatch]

/-- Sanity check on the agreement hypothesis: every finite or omega history
agrees with itself under the zero translation, so `bondWindowMovieLemma` has
satisfiable hypotheses for every source whose seed lies on the retained shore
and whose result has a clear seed boundary. -/
theorem bondMoviesAgree_refl (S : System d Label) (source : SeededSource S)
    (window : Geometry.Window d) :
    BondMoviesAgreeUpToTranslation S source source window 0 := by
  have hwindow : window.translate 0 = window := by
    ext p
    simp [Geometry.Window.translate]
  intro candidate
  rw [hwindow, translate_zero_movie]

end

end Movies

end Tile



end

-- source: Tile.Movies.SeededBondGeneral
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The mate of an eventually bonded event is eventually bonded once its own
tile carries the matching glue. -/
theorem eventuallyBonded_of_mate (glue : GluePhysics Label)
    {final : RawAssembly d (GluePort Label)} {event mate : Event d Label}
    (hbonded : EventuallyBonded glue final event)
    (hsource : mate.source = event.face.neighbor)
    (hdirection : mate.direction = event.direction.opposite)
    (htile : ∃ tile, final mate.source = some tile ∧
      tile mate.direction = some mate.label) :
    EventuallyBonded glue final mate := by
  rw [eventuallyBonded_iff] at hbonded ⊢
  have hface : mate.face = event.face.mate := by
    apply Geometry.Face.ext
    · simp [Event.face, hsource]
    · simp [Event.face, hdirection, Geometry.Face.mate]
  refine ⟨?_, ?_⟩
  · show 0 < faceStrength glue.interactionLaw final mate.face
    rw [hface, faceStrength_mate]
    exact hbonded.1
  · obtain ⟨tile, hfinal, hport⟩ := htile
    rw [hfinal]
    exact hport

/-- A generated placement event carries the final tile's glue. -/
theorem final_port_of_mem_movieOf (S : System d Label)
    {start final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements final)
    (window : Geometry.Window d)
    {batch : Batch d Label} (hbatch : batch ∈ movieOf placements window)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    ∃ tile, final.1 event.source = some tile ∧
      tile event.direction = some event.label := by
  rcases (mem_movieOf_iff placements window batch).mp hbatch with
    ⟨placement, hplacement, hgenerated⟩
  have hdata := (mem_eventsOf_iff window placement.position placement.tile
    event).mp (event_of_nonemptyBatchOf_eq_some window placement.position
      placement.tile hgenerated hevent)
  refine ⟨placement.tile, ?_, hdata.1⟩
  rw [hdata.2.1]
  exact run.final_value_of_mem S hplacement

omit [DecidableEq Label] in
/-- The seeded mate test splits into a seed mate or a placement mate. -/
theorem seededHasMateEvent_iff (glue : GluePhysics Label)
    (seedSet : Finset (Event d Label)) (movie : List (Batch d Label))
    (event : Event d Label) :
    SeededMovie.HasMateEvent glue ⟨seedSet, movie⟩ event ↔
      SeedMate glue seedSet event ∨ HasMateEvent glue movie event := by
  constructor
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    rcases hmate with hseed | ⟨batch, hbatch, hmateBatch⟩
    · exact Or.inl ⟨hstrength, mate, hseed, hsource, hdirection, hlabel⟩
    · exact Or.inr ⟨hstrength, batch, hbatch, mate, hmateBatch, hsource,
        hdirection, hlabel⟩
  · rintro (⟨hstrength, mate, hseed, hsource, hdirection, hlabel⟩ |
      ⟨hstrength, batch, hbatch, mate, hmateBatch, hsource, hdirection,
        hlabel⟩)
    · exact ⟨hstrength, mate, Or.inl hseed, hsource, hdirection, hlabel⟩
    · exact ⟨hstrength, mate, Or.inr ⟨batch, hbatch, hmateBatch⟩, hsource,
        hdirection, hlabel⟩

/-- Clearance-free stage characterization of bonding, split by mate kind. -/
theorem eventuallyBonded_iff_seedMate_or_hasMate (S : System d Label)
    {final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d)
    {batch : Batch d Label} (hbatch : batch ∈ movieOf placements window)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    EventuallyBonded S.glue final.1 event ↔
      SeedMate S.glue (seedEvents S.seed S.seed_finite window) event ∨
        HasMateEvent S.glue (movieOf placements window) event :=
  (eventuallyBonded_iff_seededMovie_hasMateEvent S run window hbatch
    hevent).trans (seededHasMateEvent_iff S.glue
      (seedEvents S.seed S.seed_finite window) (movieOf placements window)
      event)

omit [DecidableEq Label] in
/-- Translating a seed set and the queried event together. -/
theorem seedMate_translate_iff (glue : GluePhysics Label)
    (v : Geometry.Position d) {first second : Finset (Event d Label)}
    (hsets : ∀ x : Event d Label, x.translate v ∈ first ↔ x ∈ second)
    (event : Event d Label) :
    SeedMate glue first (event.translate v) ↔ SeedMate glue second event := by
  constructor
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    have hback : (mate.translate (-v)).translate v = mate :=
      Event.translate_neg_left v mate
    refine ⟨by simpa using hstrength, mate.translate (-v),
      (hsets _).mp (by rw [hback]; exact hmate), ?_, ?_, ?_⟩
    · have hsrc : ((mate.translate (-v)).translate v).source =
          (event.translate v).face.neighbor := by
        rw [hback]
        exact hsource
      rw [Event.translate_source, Event.face_translate,
        Geometry.Face.translate_neighbor] at hsrc
      have h := congrArg (Geometry.Position.translate (-v)) hsrc
      simpa using h
    · rw [Event.translate_direction, hdirection, Event.translate_direction]
    · rw [Event.translate_label, hlabel, Event.translate_label]
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    refine ⟨by simpa using hstrength, mate.translate v, (hsets mate).mpr hmate,
      ?_, ?_, ?_⟩
    · rw [Event.translate_source, hsource, Event.face_translate,
        Geometry.Face.translate_neighbor]
    · rw [Event.translate_direction, hdirection, Event.translate_direction]
    · rw [Event.translate_label, hlabel, Event.translate_label]

theorem mem_bondedSeedEvents_iff (S : System d Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    (event : Event d Label) :
    event ∈ bondedSeedEvents S final window ↔
      event ∈ seedEvents S.seed S.seed_finite window ∧
        EventuallyBonded S.glue final event := by
  unfold bondedSeedEvents
  rw [Finset.mem_filter]
  rfl

/-- Filtering the seed events against a later assembly keeps every seed mate
of a placement event. -/
theorem seedMate_bondedSeedEvents_iff (S : System d Label)
    {final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d) {later : RawAssembly d (GluePort Label)}
    (hlater : Configuration.IsSubconfiguration final.1 later)
    {batch : Batch d Label} (hbatch : batch ∈ movieOf placements window)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    SeedMate S.glue (bondedSeedEvents S later window) event ↔
      SeedMate S.glue (seedEvents S.seed S.seed_finite window) event := by
  constructor
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    exact ⟨hstrength, mate, ((mem_bondedSeedEvents_iff S later window
      mate).mp hmate).1, hsource, hdirection, hlabel⟩
  · rintro ⟨hstrength, mate, hmate, hsource, hdirection, hlabel⟩
    have hbonded : EventuallyBonded S.glue final.1 event :=
      (eventuallyBonded_iff_seedMate_or_hasMate S run window hbatch
        hevent).mpr (Or.inl ⟨hstrength, mate, hmate, hsource, hdirection,
          hlabel⟩)
    obtain ⟨tile, hseedTile, hport, _⟩ :=
      seedEvent_sound S.seed S.seed_finite window hmate
    have hseedFinal : Configuration.IsSubconfiguration S.seed final.1 :=
      run.isSubconfiguration S
    have hmateBonded : EventuallyBonded S.glue later mate :=
      eventuallyBonded_of_mate S.glue
        (eventuallyBonded_mono S.glue hlater hbonded) hsource hdirection
        ⟨tile, hlater _ _ (hseedFinal _ _ hseedTile), hport⟩
    exact ⟨hstrength, mate,
      (mem_bondedSeedEvents_iff S later window mate).mpr ⟨hmate, hmateBonded⟩,
      hsource, hdirection, hlabel⟩

/-- Clearance-free form of `hasMateEvent_bondTrace_iff`. -/
theorem hasMateEvent_bondTrace_iff_of_seeded (S : System d Label)
    {final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d) {later : RawAssembly d (GluePort Label)}
    (hlater : Configuration.IsSubconfiguration final.1 later)
    {batch : Batch d Label} (hbatch : batch ∈ movieOf placements window)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    HasMateEvent S.glue (bondTrace S.glue later (movieOf placements window))
        event ↔
      HasMateEvent S.glue (movieOf placements window) event := by
  constructor
  · rintro ⟨hstrength, filtered, hfiltered, mate, hmate, hsource, hdirection,
      hlabel⟩
    rcases exists_mem_of_mem_bondTrace S.glue later hfiltered hmate with
      ⟨original, horiginal, hmateOriginal, _⟩
    exact ⟨hstrength, original, horiginal, mate, hmateOriginal, hsource,
      hdirection, hlabel⟩
  · rintro ⟨hstrength, mateBatch, hmateBatch, mate, hmate, hsource,
      hdirection, hlabel⟩
    have hbonded : EventuallyBonded S.glue final.1 event :=
      (eventuallyBonded_iff_seedMate_or_hasMate S run window hbatch
        hevent).mpr (Or.inr ⟨hstrength, mateBatch, hmateBatch, mate, hmate,
          hsource, hdirection, hlabel⟩)
    obtain ⟨tile, hfinal, hport⟩ :=
      final_port_of_mem_movieOf S run window hmateBatch hmate
    have hmateBonded : EventuallyBonded S.glue later mate :=
      eventuallyBonded_of_mate S.glue
        (eventuallyBonded_mono S.glue hlater hbonded) hsource hdirection
        ⟨tile, hlater _ _ hfinal, hport⟩
    rcases exists_mem_bondTrace_of_bonded S.glue later hmateBatch hmate
        hmateBonded with ⟨filtered, hfiltered, hmateFiltered⟩
    exact ⟨hstrength, filtered, hfiltered, mate, hmateFiltered, hsource,
      hdirection, hlabel⟩

/-- **Seeded stage bond movies from complete bond movies.**  The
clearance-free form of `bondTrace_eq_translate_of_later`: the bonded seed
parts (against the complete results) also agree after translation. -/
theorem bondTrace_eq_translate_of_later_seeded (S : System d Label)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window d) (v : Geometry.Position d)
    {leftLater rightLater : RawAssembly d (GluePort Label)}
    (hleftLater : Configuration.IsSubconfiguration leftFinal.1 leftLater)
    (hrightLater : Configuration.IsSubconfiguration rightFinal.1 rightLater)
    (hseed : ∀ x : Event d Label,
      x.translate v ∈ bondedSeedEvents S leftLater leftWindow ↔
        x ∈ bondedSeedEvents S rightLater rightWindow)
    (hfull : bondTrace S.glue leftLater (movieOf leftPlacements leftWindow) =
      translate v
        (bondTrace S.glue rightLater (movieOf rightPlacements rightWindow)))
    {leftPrefix rightPrefix : List S.Placement}
    (hleftPrefix : leftPrefix <+: leftPlacements)
    (hrightPrefix : rightPrefix <+: rightPlacements)
    (hprefix : bondTrace S.glue leftLater (movieOf leftPrefix leftWindow) =
      translate v
        (bondTrace S.glue rightLater (movieOf rightPrefix rightWindow))) :
    bondTrace S.glue leftFinal.1 (movieOf leftPrefix leftWindow) =
      translate v
        (bondTrace S.glue rightFinal.1 (movieOf rightPrefix rightWindow)) := by
  have hleftMovie : movieOf leftPrefix leftWindow <+:
      movieOf leftPlacements leftWindow := hleftPrefix.filterMap _
  have hrightMovie : movieOf rightPrefix rightWindow <+:
      movieOf rightPlacements rightWindow := hrightPrefix.filterMap _
  rw [← bondTrace_bondTrace_of_mono S.glue hleftLater
      (movieOf leftPrefix leftWindow),
    ← bondTrace_bondTrace_of_mono S.glue hrightLater
      (movieOf rightPrefix rightWindow),
    hprefix]
  apply bondTrace_eq_translate_of_eventuallyBonded_iff
  intro batch hbatch event hevent
  rcases exists_mem_of_mem_bondTrace S.glue rightLater hbatch hevent with
    ⟨rightBatch, hrightBatch, hrightEvent, _⟩
  have hrightFull : rightBatch ∈ movieOf rightPlacements rightWindow :=
    hrightMovie.sublist.subset hrightBatch
  have hleftFiltered : batch.translate v ∈
      bondTrace S.glue leftLater (movieOf leftPrefix leftWindow) := by
    rw [hprefix]
    exact List.mem_map.mpr ⟨batch, hbatch, rfl⟩
  have hleftEventFiltered : event.translate v ∈ (batch.translate v).events := by
    rw [Batch.translate_events]
    exact List.mem_map.mpr ⟨event, hevent, rfl⟩
  rcases exists_mem_of_mem_bondTrace S.glue leftLater hleftFiltered
      hleftEventFiltered with ⟨leftBatch, hleftBatch, hleftEvent, _⟩
  have hleftFull : leftBatch ∈ movieOf leftPlacements leftWindow :=
    hleftMovie.sublist.subset hleftBatch
  calc
    EventuallyBonded S.glue leftFinal.1 (event.translate v) ↔
        SeedMate S.glue (seedEvents S.seed S.seed_finite leftWindow)
            (event.translate v) ∨
          HasMateEvent S.glue (movieOf leftPlacements leftWindow)
            (event.translate v) :=
      eventuallyBonded_iff_seedMate_or_hasMate S leftRun leftWindow hleftFull
        hleftEvent
    _ ↔ SeedMate S.glue (bondedSeedEvents S leftLater leftWindow)
            (event.translate v) ∨
          HasMateEvent S.glue
            (bondTrace S.glue leftLater (movieOf leftPlacements leftWindow))
            (event.translate v) :=
      or_congr
        (seedMate_bondedSeedEvents_iff S leftRun leftWindow hleftLater
          hleftFull hleftEvent).symm
        (hasMateEvent_bondTrace_iff_of_seeded S leftRun leftWindow hleftLater
          hleftFull hleftEvent).symm
    _ ↔ SeedMate S.glue (bondedSeedEvents S rightLater rightWindow) event ∨
          HasMateEvent S.glue
            (bondTrace S.glue rightLater (movieOf rightPlacements rightWindow))
            event := by
      rw [hfull]
      exact or_congr (seedMate_translate_iff S.glue v hseed event)
        (hasMateEvent_translate_iff S.glue v _ event)
    _ ↔ SeedMate S.glue (seedEvents S.seed S.seed_finite rightWindow) event ∨
          HasMateEvent S.glue (movieOf rightPlacements rightWindow) event :=
      or_congr
        (seedMate_bondedSeedEvents_iff S rightRun rightWindow hrightLater
          hrightFull hrightEvent)
        (hasMateEvent_bondTrace_iff_of_seeded S rightRun rightWindow
          hrightLater hrightFull hrightEvent)
    _ ↔ EventuallyBonded S.glue rightFinal.1 event :=
      (eventuallyBonded_iff_seedMate_or_hasMate S rightRun rightWindow
        hrightFull hrightEvent).symm

/-- A bonded source-seed endpoint whose translate is a target seed event is
matched in the sense of the finite scheduler. -/
theorem seedEndpointMatch_of_bondedSeedEvents (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (sourceFinal : S.State) {later : RawAssembly d (GluePort Label)}
    (hlater : Configuration.IsSubconfiguration sourceFinal.1 later)
    (hseed : ∀ event, event ∈ bondedSeedEvents S later window →
      event.translate translation ∈
        seedEvents S.seed S.seed_finite (window.translate translation)) :
    SeedEndpointMatch S window translation sourceFinal := by
  intro q sourceTile direction hsourceFinal hboundary hpositive hsourceSeed
  rcases exists_label_of_positiveBond S.glue sourceFinal.1
      (Geometry.Face.based q direction) hpositive with
    ⟨observedSource, _neighborTile, label, hobservedSource, _hneighbor,
      hsourcePort, _hneighborPort, _hstrength⟩
  have hobservedAtQ : sourceFinal.1 q = some observedSource := by
    simpa using hobservedSource
  have hsourceTile : observedSource = sourceTile :=
    Configuration.value_unique hobservedAtQ hsourceFinal
  subst observedSource
  let sourceEvent : Event d Label := ⟨q, direction, label⟩
  have hsourceEvent : sourceEvent ∈
      seedEvents S.seed S.seed_finite window := by
    apply seedEvent_complete S.seed S.seed_finite window sourceEvent
      sourceTile hsourceSeed hsourcePort
    simpa [sourceEvent, Event.face] using hboundary
  have hsourceBonded : EventuallyBonded S.glue later sourceEvent := by
    rw [eventuallyBonded_iff]
    refine ⟨hpositive.mono hlater, ?_⟩
    have hlaterSource : later sourceEvent.source = some sourceTile :=
      hlater q sourceTile hsourceFinal
    rw [hlaterSource]
    exact hsourcePort
  have htarget := hseed sourceEvent
    ((mem_bondedSeedEvents_iff S later window sourceEvent).mpr
      ⟨hsourceEvent, hsourceBonded⟩)
  rcases seedEvent_sound S.seed S.seed_finite
      (window.translate translation) htarget with
    ⟨targetTile, htargetSeed, htargetPort, _htargetBoundary⟩
  exact ⟨targetTile, htargetSeed, htargetPort.trans hsourcePort.symm⟩

/-- One clearance-free finite splice block between synchronized stages. -/
theorem seededStagedSplice_step {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (hagree : SeededBondAgree left right window translation)
    {i j i' j' : ℕ} (hi : i ≤ i') (hj : j ≤ j')
    (hearlier : left.bondPrefix window i = translate (-translation)
      (right.bondPrefix (window.translate translation) j))
    (hlater : left.bondPrefix window i' = translate (-translation)
      (right.bondPrefix (window.translate translation) j'))
    {hybrid : S.State}
    (hhybrid : hybrid.1 = hybridRaw window translation (left.state i).1
      (right.state j).1) :
    ∃ finish : S.State, S.FiniteProduces hybrid finish ∧
      finish.1 = hybridRaw window translation (left.state i').1
        (right.state j').1 := by
  obtain ⟨leftSegment, hleftSplit, leftSuffix⟩ := left.exists_segment hi
  obtain ⟨rightSegment, hrightSplit, rightSuffix⟩ := right.exists_segment hj
  have hfull := bondTrace_eq_translate_of_later_seeded S (left.run i')
    (right.run j') window (window.translate translation) (-translation)
    (left.state_le_limitRaw i') (right.state_le_limitRaw j') hagree.seed
    hlater List.prefix_rfl List.prefix_rfl hlater
  have hprefix := bondTrace_eq_translate_of_later_seeded S (left.run i')
    (right.run j') window (window.translate translation) (-translation)
    (left.state_le_limitRaw i') (right.state_le_limitRaw j') hagree.seed
    hlater (left.placements_stepFamily.mono hi)
    (right.placements_stepFamily.mono hj) hearlier
  have hglobal : bondMovieOf S.glue (left.state i').1 window
      (left.placements i') =
        normalizedBondMovie S.glue (right.state j').1 window translation
          (right.placements j') := by
    unfold normalizedBondMovie
    rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
    exact hfull
  have hremaining : bondMovieOf S.glue (left.state i').1 window leftSegment =
      normalizedBondMovie S.glue (right.state j').1 window translation
        rightSegment := by
    unfold normalizedBondMovie
    rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
    rw [hleftSplit, hrightSplit, movieOf_append, movieOf_append,
      bondTrace_append, bondTrace_append, translate_append, hprefix] at hfull
    exact List.append_cancel_left hfull
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  have hmatchLeft : SeedEndpointMatch S window translation (left.state i') :=
    seedEndpointMatch_of_bondedSeedEvents S window translation (left.state i')
      (left.state_le_limitRaw i') (by
        intro event hevent
        have h := (hagree.seed (event.translate translation)).mp
          (by rw [Event.translate_neg]; exact hevent)
        exact ((mem_bondedSeedEvents_iff S _ _ _).mp h).1)
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) (right.state j') :=
    seedEndpointMatch_of_bondedSeedEvents S (window.translate translation)
      (-translation) (right.state j') (right.state_le_limitRaw j') (by
        intro event hevent
        rw [hwindow]
        have h := (hagree.seed event).mpr hevent
        exact ((mem_bondedSeedEvents_iff S _ _ _).mp h).1)
  exact finiteSplice_from_with_seedInterface S window translation
    (left.run i') (right.run j') leftSuffix rightSuffix hglobal hremaining
    hmatchLeft hmatchRight
    (fun {_} hseed => seedEndpointTransfer_of_targetSeed S window translation
      (left.state i') _ hseed)
    (fun {_} hseed => seedEndpointTransfer_of_targetSeed S
      (window.translate translation) (-translation) (right.state j') _ hseed)
    (left.seed_le_state i) (right.seed_le_state j) hhybrid

/-- Seeded bond-submovie agreement is symmetric after reversing the
translation, in the second history's frame. -/
theorem SeededBondAgree.symm {S : System d Label}
    {left right : StagedHistory S} {window : Geometry.Window d}
    {translation : Geometry.Position d}
    (hagree : SeededBondAgree left right window translation) :
    SeededBondAgree right left (window.translate translation)
      (-translation) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  refine ⟨?_, ?_⟩
  · intro x
    rw [hwindow, neg_neg]
    have h := hagree.seed (x.translate translation)
    rw [Event.translate_neg] at h
    exact h.symm
  · rw [hwindow]
    exact PrefixAgree.symm hagree.placements

/-- **Corollary 3.4 for staged histories without seed clearance, both
hybrids.** -/
theorem seededStagedBondWindowMovieLemma {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hagree : SeededBondAgree left right window translation) :
    (∃ first : S.State, S.Produces S.seedState first ∧
      first.1 = hybridRaw window translation left.limitRaw right.limitRaw) ∧
    (∃ second : S.State, S.Produces S.seedState second ∧
      second.1 = hybridRaw (window.translate translation) (-translation)
        right.limitRaw left.limitRaw) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := by
    ext p
    simp [Geometry.Window.translate]
  refine ⟨?_, ?_⟩
  · apply stagedSplice_of_sync left right window translation hseedLeft
      hseedRight hagree.placements
    intro i j i' j' hi hj hearlier hlater hybrid hhybrid
    exact seededStagedSplice_step left right window translation hagree hi hj
      hearlier hlater hhybrid
  · have hseedMirror : S.seed.support ⊆
        ((window.translate translation).translate (-translation)).shore
          false := by
      rw [hwindow]
      exact hseedLeft
    have hmirror := hagree.symm
    apply stagedSplice_of_sync right left (window.translate translation)
      (-translation) hseedRight hseedMirror hmirror.placements
    intro i j i' j' hi hj hearlier hlater hybrid hhybrid
    exact seededStagedSplice_step right left (window.translate translation)
      (-translation) hmirror hi hj hearlier hlater hhybrid

/-- **Corollary 3.4, all sequence lengths, without seed-boundary clearance.**

Long edition p. 17: "The statement of Lemma 3.3 holds if the window movies
`M_{α,w}` and `M_{β,w'}` are replaced by their bond-forming submovies."
`left` and `right` are finite or infinite assembly sequences from the
anchored seed (`l, m ∈ ℤ⁺ ∪ {∞}`).  The bond-forming submovie of each consists
of its time-zero seed glues on the window and its placement batches on the
window, both restricted to glues that form positive bonds in its result;
`hagrees` says the two agree after translating by `w' = w + c`.  Both hybrids
`α_L ∪ β'_R` and `β_L ∪ α'_R` are producible, each in the natural frame of its
seed-side source.  The only premise added to the printed statement is that the
whole seed lies on the retained shore of both windows. -/
theorem seededBondWindowMovieLemma_proof (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (left right : SeededSource S)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : SeededBondMoviesAgreeUpToTranslation S left right window
      translation) :
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            (right.resultRaw S) (left.resultRaw S) := by
  have h := seededStagedBondWindowMovieLemma left.staged right.staged window
    translation hseedLeft hseedRight hagrees
  rw [SeededSource.staged_limitRaw, SeededSource.staged_limitRaw] at h
  exact h

/-- Sanity check: every finite or omega history satisfies the seeded
agreement with itself under the zero translation. -/
theorem seededBondMoviesAgree_refl (S : System d Label)
    (source : SeededSource S) (window : Geometry.Window d) :
    SeededBondMoviesAgreeUpToTranslation S source source window 0 := by
  have hwindow : window.translate 0 = window := by
    ext p
    simp [Geometry.Window.translate]
  refine ⟨?_, bondMoviesAgree_refl S source window⟩
  intro x
  rw [hwindow, neg_zero, Event.translate_zero]

end

end Movies

end Tile



end

-- source: Tile.Movies.OmegaExample
section

namespace Tile

namespace Movies

namespace OmegaExample

open ATAM

theorem pos_injective : Function.Injective pos := by
  intro a b h
  have := congrFun h 0
  have h0 : (a : ℤ) = b := by simpa using this
  exact_mod_cast h0

/-- The result of the run has infinite support: the sequence is genuinely
infinite, not eventually constant. -/
theorem run_limit_infinite : (run.limitRaw system).support.Infinite := by
  apply Set.infinite_of_injective_forall_mem pos_injective
  intro n
  have hstage : (run.state n).1 (pos n) = some lineTile := by
    change (lineState n).1.1 (pos n) = some lineTile
    rw [(lineState n).2]
    exact lineRaw_pos_self n
  have hlimit := run.stage_le_limitRaw system n (pos n) lineTile hstage
  show run.limitRaw system (pos n) ≠ none
  rw [hlimit]
  exact Option.some_ne_none _

theorem window_translate_zero : window.translate 0 = window := by
  funext p
  simp [Geometry.Window.translate]

theorem seed_on_false_shore : system.seed.support ⊆ window.shore false := by
  intro p hp
  change p ∈ rawSeed.support at hp
  rw [rawSeed_support, Set.mem_singleton_iff] at hp
  subst hp
  simp [Geometry.Window.shore, window]

theorem seed_on_false_shore_translate :
    system.seed.support ⊆ (window.translate 0).shore false := by
  rw [window_translate_zero]
  exact seed_on_false_shore

/-- **Corollary 3.4 (no seed clearance) on an infinite sequence.** -/
theorem lineBondWindowMovieLemma :
    (∃ first : system.State,
        system.Produces system.seedState first ∧
          first.1 = hybridRaw window 0 (run.limitRaw system)
            (run.limitRaw system)) ∧
      ∃ second : system.State,
        system.Produces system.seedState second ∧
          second.1 = hybridRaw (window.translate 0) (-0)
            (run.limitRaw system) (run.limitRaw system) :=
  seededBondWindowMovieLemma_proof system window 0 (.omega run) (.omega run)
    seed_on_false_shore seed_on_false_shore_translate
    (seededBondMoviesAgree_refl system (.omega run) window)

end OmegaExample

end Movies

end Tile



end

section
open Tile in
open Tile.Movies in
open Tile.ATAM in
theorem solution :
    ∀ {d : ℕ} {Label : Type*} [DecidableEq Label] (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (left right : SeededSource S)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : SeededBondMoviesAgreeUpToTranslation S left right window
      translation),
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            (right.resultRaw S) (left.resultRaw S) :=
  @Tile.Movies.seededBondWindowMovieLemma_proof
end
