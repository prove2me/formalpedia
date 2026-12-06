-- Prove2me | solution 1 for Tile.Movies.seededWindowMovieLemma
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:22:24.772714+00:00
-- url     : https://prove2.me/submissions/4ec37a7b-407e-4af7-a061-831b61a4fc9b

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
import Definitions.hex_bf.hex_68.Def_Tile_Movies_Counterexamples_TranslatedSeedBoundary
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

-- source: Tile.Movies.Trace
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

/-- Event generation is covariant when both the placement and its window are
translated. -/
theorem eventAt_translate (v : Geometry.Position d)
    (window : Geometry.Window d) (position : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (direction : Geometry.Direction d) :
    eventAt (window.translate v) (Geometry.Position.translate v position)
        tile direction =
      (eventAt window position tile direction).map (Event.translate v) := by
  have hneighbor :
      Geometry.Position.translate direction.step
          (Geometry.Position.translate v position) =
        Geometry.Position.translate v
          (Geometry.Position.translate direction.step position) :=
    Geometry.Position.translate_commute direction.step v position
  unfold eventAt
  cases hport : tile direction with
  | none => rfl
  | some label =>
      rw [hneighbor, Geometry.Window.translate_apply,
        Geometry.Window.translate_apply]
      by_cases hside : window position =
          window (Geometry.Position.translate direction.step position)
      · simp [hside]
      · simp [hside, Event.translate]

theorem eventsOf_translate (v : Geometry.Position d)
    (window : Geometry.Window d) (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    eventsOf (window.translate v) (Geometry.Position.translate v position) tile =
      (eventsOf window position tile).map (Event.translate v) := by
  unfold eventsOf
  induction directions d with
  | nil => rfl
  | cons direction rest ih =>
      simp only [List.filterMap_cons]
      rw [eventAt_translate]
      cases hevent : eventAt window position tile direction <;>
        simp [ih]

end

end Movies

end Tile



end

-- source: Tile.Movies.SeedTrace
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

namespace SeededMovie

/-- Translating and then translating back recovers both the unordered seed
interface and the chronological placement movie. -/
@[simp]
theorem translate_neg (v : Geometry.Position d)
    (movie : SeededMovie d Label) :
    (movie.translate v).translate (-v) = movie := by
  classical
  ext
  · simp [translate, Finset.image_image, Function.comp_def]
  · simp [translate]

/-- Inverse translation also cancels in the opposite order. -/
@[simp]
theorem translate_neg_left (v : Geometry.Position d)
    (movie : SeededMovie d Label) :
    (movie.translate (-v)).translate v = movie := by
  simpa using translate_neg (-v) movie

end SeededMovie

variable [DecidableEq Label]

end

end Movies

end Tile



end

-- source: Tile.Movies.OmegaTrace
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace OmegaSynchronization

variable (S : System d Label)
  (left right : S.OmegaSequence S.seedState)
  (leftWindow rightWindow : Geometry.Window d)
  (translation : Geometry.Position d)

/-- Both source cursors are cofinal, quantitatively, without a fairness
premise on either source sequence. -/
theorem stages_indices_lower
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation) (n : ℕ) :
    n ≤ (stages S left right leftWindow rightWindow translation hagrees n).leftIndex ∧
      n ≤ (stages S left right leftWindow rightWindow translation hagrees n).rightIndex := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
      exact ⟨(Nat.succ_le_succ ih.1).trans
          (stages_leftIndex_succ_lower S left right leftWindow rightWindow
            translation hagrees n),
        (Nat.succ_le_succ ih.2).trans
          (stages_rightIndex_succ_lower S left right leftWindow rightWindow
            translation hagrees n)⟩

end OmegaSynchronization

end

end Movies

end Tile



end

-- source: Tile.Movies.OmegaSplice
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

/-- Pointwise extension of both source assemblies extends their two-shore
hybrid.  The proof is deliberately shore-local: a false-shore value is
transported through the left inclusion, while a true-shore value is
transported through the right inclusion at the normalized coordinate. -/
theorem hybridRaw_mono {window : Geometry.Window d}
    {translation : Geometry.Position d}
    {leftEarlier leftLater rightEarlier rightLater :
      RawAssembly d (GluePort Label)}
    (hleft : Configuration.IsSubconfiguration leftEarlier leftLater)
    (hright : Configuration.IsSubconfiguration rightEarlier rightLater) :
    Configuration.IsSubconfiguration
      (hybridRaw window translation leftEarlier rightEarlier)
      (hybridRaw window translation leftLater rightLater) := by
  intro p tile htile
  cases hside : window p with
  | false =>
      rw [hybridRaw_of_false _ _ _ _ hside] at htile ⊢
      exact hleft p tile htile
  | true =>
      rw [hybridRaw_of_true _ _ _ _ hside] at htile ⊢
      exact hright (p - (-translation)) tile htile

variable [DecidableEq Label]

/-- Cofinal finite source approximations commute with the pointwise two-shore
hybrid.  This is the limit theorem behind the omega Window Movie Lemma: it
uses finite birth in each source chain, not a fairness premise or a visual
continuity assumption about the separating window. -/
theorem omegaChain_limit_eq_hybridRaw_of_cofinal
    (S : System d Label)
    {leftInitial rightInitial : S.State}
    (left : S.OmegaSequence leftInitial)
    (right : S.OmegaSequence rightInitial)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (chain : Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)))
    (leftIndex rightIndex : ℕ → ℕ)
    (hraw : ∀ n, chain.state n =
      hybridRaw window translation (left.state (leftIndex n)).1
        (right.state (rightIndex n)).1)
    (hleftCofinal : ∀ k, ∃ n, k ≤ leftIndex n)
    (hrightCofinal : ∀ k, ∃ n, k ≤ rightIndex n) :
    chain.limit = hybridRaw window translation
      (left.limitRaw S) (right.limitRaw S) := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply chain.limit_least
    intro n p tile htile
    rw [hraw n] at htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile ⊢
        exact left.stage_le_limitRaw S (leftIndex n) p tile htile
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile ⊢
        exact right.stage_le_limitRaw S (rightIndex n)
          (p - (-translation)) tile htile
  · intro p tile htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile
        rcases (left.limitRaw_eq_some_iff S p tile).mp htile with ⟨k, hk⟩
        rcases hleftCofinal k with ⟨n, hn⟩
        apply chain.stage_le_limit n p tile
        rw [hraw n, hybridRaw_of_false _ _ _ _ hside]
        exact left.state_mono S hn p tile hk
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile
        rcases (right.limitRaw_eq_some_iff S (p - (-translation)) tile).mp
            htile with ⟨k, hk⟩
        rcases hrightCofinal k with ⟨n, hn⟩
        apply chain.stage_le_limit n p tile
        rw [hraw n, hybridRaw_of_true _ _ _ _ hside]
        exact right.state_mono S hn (p - (-translation)) tile hk

namespace OmegaSynchronization

variable (S : System d Label)
  (left right : S.OmegaSequence S.seedState)
  (leftWindow rightWindow : Geometry.Window d)
  (translation : Geometry.Position d)

end OmegaSynchronization

end

end Movies

end Tile



end

-- source: Tile.Movies.SeededSplice
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace SeededMovie

end SeededMovie

/-- A finite splice from complete time-zero-inclusive movie equality.  The
whole anchored seed remains on the retained shore of each source window, but
positive boundary bonds may be owned by seed tiles: equality of the unordered
seed snapshots matches those endpoints, and source-run monotonicity persists
them throughout the common scheduler. -/
theorem finiteSeededWindowSplice
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hmovie : seededMovieOf S leftPlacements window =
      (seededMovieOf S rightPlacements
        (window.translate translation)).translate (-translation)) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = hybridRaw window translation leftFinal.1 rightFinal.1 := by
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S window
    translation leftRun rightRun hmovie
  have hseedEvents : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite
        (window.translate translation)).image
          (Event.translate (-translation)) := by
    have hseedFields := congrArg SeededMovie.seed hmovie
    change seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite
        (window.translate translation)).image
          (Event.translate (-translation)) at hseedFields
    exact hseedFields
  -- Under `hseedLeft`, the base-frame source-seed branch is unreachable on
  -- the imported true shore.  The reverse-frame match below is the live
  -- transfer; retaining both directions keeps the scheduler symmetric.
  have hmatchLeft : SeedEndpointMatch S window translation leftFinal :=
    seedEndpointMatch_of_seedEvents_eq S window translation leftFinal
      hseedEvents
  have hmovieSwap : seededMovieOf S rightPlacements
        (window.translate translation) =
      (seededMovieOf S leftPlacements
        ((window.translate translation).translate (-translation))).translate
          (-(-translation)) := by
    have hinverse := congrArg (SeededMovie.translate translation) hmovie
    simpa using hinverse.symm
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) rightFinal :=
    seedEndpointMatch_of_seedEvents_eq S (window.translate translation)
      (-translation) rightFinal (by
        have hseedFields := congrArg SeededMovie.seed hmovieSwap
        change seedEvents S.seed S.seed_finite
            (window.translate translation) =
          (seedEvents S.seed S.seed_finite
            ((window.translate translation).translate
              (-translation))).image
                (Event.translate (-(-translation))) at hseedFields
        exact hseedFields)
  have hinitial : S.seedState.1 = hybridRaw window translation
      S.seedState.1 S.seedState.1 := by
    change S.seed = hybridRaw window translation S.seed S.seed
    exact (hybridRaw_seed window translation S.seed hseedLeft hseedRight).symm
  exact finiteSplice_from_with_seedInterface S window translation
    leftRun rightRun leftRun rightRun hglobal hglobal hmatchLeft hmatchRight
    (fun {_} hseed => seedEndpointTransfer_of_targetSeed S window translation
      leftFinal _ hseed)
    (fun {_} hseed => seedEndpointTransfer_of_targetSeed S
      (window.translate translation) (-translation) rightFinal _ hseed)
    (Configuration.isSubconfiguration_refl S.seed)
    (Configuration.isSubconfiguration_refl S.seed) hinitial

/-- The independently reconstructed finite splice in the second run's natural
seed frame.  This is the strongest anchored-seed repair of the paper's false
globally translated second conclusion: the finished production itself is
never translated away from the fixed seed. -/
theorem finiteSeededWindowSplice_mirror
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hmovie : seededMovieOf S leftPlacements window =
      (seededMovieOf S rightPlacements
        (window.translate translation)).translate (-translation)) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = hybridRaw (window.translate translation) (-translation)
          rightFinal.1 leftFinal.1 := by
  have hmovieSwap : seededMovieOf S rightPlacements
        (window.translate translation) =
      (seededMovieOf S leftPlacements
        ((window.translate translation).translate (-translation))).translate
          (-(-translation)) := by
    have hinverse := congrArg (SeededMovie.translate translation) hmovie
    simpa using hinverse.symm
  exact finiteSeededWindowSplice S (window.translate translation)
    (-translation) rightRun leftRun hseedRight (by simpa using hseedLeft)
      hmovieSwap

/-- Both natural-frame finite hybrids are producible under complete seeded
movie equality.  No seed-bond clearance or singleton-seed restriction is
present in this strongest finite statement. -/
theorem finiteSeededWindowMovieLemma
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hmovie : seededMovieOf S leftPlacements window =
      (seededMovieOf S rightPlacements
        (window.translate translation)).translate (-translation)) :
    (∃ first : S.State,
      S.FiniteProduces S.seedState first ∧
        first.1 = hybridRaw window translation leftFinal.1 rightFinal.1) ∧
    (∃ second : S.State,
      S.FiniteProduces S.seedState second ∧
        second.1 = hybridRaw (window.translate translation) (-translation)
          rightFinal.1 leftFinal.1) := by
  exact ⟨finiteSeededWindowSplice S window translation leftRun rightRun
      hseedLeft hseedRight hmovie,
    finiteSeededWindowSplice_mirror S window translation leftRun rightRun
      hseedLeft hseedRight hmovie⟩

end

end Movies

end Tile



end

-- source: Tile.Movies.Counterexamples.TranslatedSeedBoundary
section

namespace Tile

namespace Movies

namespace Counterexamples

namespace TranslatedSeedBoundary

open ATAM

/-- `A`'s east port carries the boundary glue. -/
theorem tileA_east_port : tileA east = some boundaryGlue := by decide

/-- `A`'s north port carries the chain glue toward `B`. -/
theorem tileA_north_port : tileA north = some chainGlue := by decide

/-- `B`'s east port carries the boundary glue. -/
theorem tileB_east_port : tileB east = some boundaryGlue := by decide

/-- `B`'s south port carries the chain glue toward `A`. -/
theorem tileB_south_port : tileB south = some chainGlue := by decide

/-- `C`'s west port carries the boundary glue. -/
theorem tileC_west_port : tileC west = some boundaryGlue := by decide

/-- The shift carries the left growth cell onto the right growth cell. -/
theorem shift_translate_cLeft :
    Geometry.Position.translate shift cLeftPos = cRightPos := by decide

/-- The inverse shift carries `B` onto `A`.  This fixes the sign of the
reverse-frame endpoint match: with `+shift` the image `![0, 2]` is not a seed
cell. -/
theorem neg_shift_translate_bPos :
    Geometry.Position.translate (-shift) bPos = aPos := by decide

/-- The system seed holds `A` at the anchor. -/
theorem system_seed_aPos : system.seed aPos = some tileA := rawSeed_aPos

/-- The system seed holds `B` above the anchor. -/
theorem system_seed_bPos : system.seed bPos = some tileB := rawSeed_bPos

/-- `A`'s east face crosses the base window into its true pocket. -/
theorem aEast_mem_boundary :
    Geometry.Face.based aPos east ∈ window.boundary :=
  (based_mem_boundary_iff window aPos east).mpr (by decide)

/-- The left growth cell's west face is the same crossing read from the true
side. -/
theorem cLeftWest_mem_boundary :
    Geometry.Face.based cLeftPos west ∈ window.boundary :=
  (based_mem_boundary_iff window cLeftPos west).mpr (by decide)

/-- `B`'s east face crosses the shifted window into its true pocket. -/
theorem bEast_mem_translated_boundary :
    Geometry.Face.based bPos east ∈ (window.translate shift).boundary :=
  (based_mem_boundary_iff (window.translate shift) bPos east).mpr (by decide)

/-- The right growth cell's west face is the same shifted crossing read from
the true side. -/
theorem cRightWest_mem_translated_boundary :
    Geometry.Face.based cRightPos west ∈
      (window.translate shift).boundary :=
  (based_mem_boundary_iff (window.translate shift) cRightPos west).mpr
    (by decide)

/-- Required fact 2, base frame: the whole two-tile seed lies on the retained
false shore of the base window. -/
theorem seed_on_left_shore : system.seed.support ⊆ window.shore false := by
  rw [system_seed_eq, rawSeed_support]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · show window aPos = false
    decide
  · show window bPos = false
    decide

/-- Required fact 2, shifted frame: the same whole seed also lies on the
retained false shore of the shifted window. -/
theorem seed_on_translated_shore :
    system.seed.support ⊆ (window.translate shift).shore false := by
  rw [system_seed_eq, rawSeed_support]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · show window.translate shift aPos = false
    decide
  · show window.translate shift bPos = false
    decide

/-- Required fact 1b, left: the one-placement history is a genuine run. -/
theorem leftRun :
    system.PlacementRun system.seedState leftPlacements leftFinal :=
  System.PlacementRun.cons cLeft_canAttach
    (System.PlacementRun.nil leftFinal)

/-- Required fact 1b, right: the two-placement history is a genuine run. -/
theorem rightRun :
    system.PlacementRun system.seedState rightPlacements rightFinal :=
  System.PlacementRun.cons cRight_canAttach
    (System.PlacementRun.cons y_canAttach
      (System.PlacementRun.nil rightFinal))

/-- The left final assembly is the seed with `C` placed at `(1,0)`. -/
theorem leftFinal_val : leftFinal.1 = rawSeed.place cLeftPos tileC := by
  rw [leftFinal, system.attachState_val]
  rfl

/-- The witness cell `(2,0)` is empty in the left final. -/
theorem leftFinal_witness : leftFinal.1 witnessPos = none := by
  rw [leftFinal_val,
    Configuration.place_of_ne _ tileC (show witnessPos ≠ cLeftPos by decide)]
  exact rawSeed_of_ne (by decide) (by decide)

/-- The right final assembly is the seed with `C` and `Y` placed. -/
theorem rightFinal_val :
    rightFinal.1 = (rawSeed.place cRightPos tileC).place yPos tileY := by
  rw [rightFinal, system.attachState_val, rightMid_val]

/-- The right final holds `Y` at `(2,1)`. -/
theorem rightFinal_yPos : rightFinal.1 yPos = some tileY := by
  rw [rightFinal_val]
  exact Configuration.place_same _ _ _

/-- The witness cell `(2,0)` is also empty in the right final. -/
theorem rightFinal_witness : rightFinal.1 witnessPos = none := by
  rw [rightFinal_val,
    Configuration.place_of_ne _ tileY (show witnessPos ≠ yPos by decide),
    Configuration.place_of_ne _ tileC
      (show witnessPos ≠ cRightPos by decide)]
  exact rawSeed_of_ne (by decide) (by decide)

/-- Complete classification of the unordered time-zero seed events of the
two-tile seed against an arbitrary window: each of the four nonblank seed
ports contributes exactly when its oriented face crosses that window. -/
theorem mem_seedEvents_system_iff (w : Geometry.Window 2)
    (event : Event 2 Label) :
    event ∈ seedEvents system.seed system.seed_finite w ↔
      (event = ⟨aPos, east, boundaryGlue⟩ ∧
          Geometry.Face.based aPos east ∈ w.boundary) ∨
        (event = ⟨aPos, north, chainGlue⟩ ∧
          Geometry.Face.based aPos north ∈ w.boundary) ∨
        (event = ⟨bPos, east, boundaryGlue⟩ ∧
          Geometry.Face.based bPos east ∈ w.boundary) ∨
        (event = ⟨bPos, south, chainGlue⟩ ∧
          Geometry.Face.based bPos south ∈ w.boundary) := by
  rw [mem_seedEvents_iff]
  constructor
  · rintro ⟨tile, hsrc, hport, hboundary⟩
    rw [system_seed_eq] at hsrc
    by_cases ha : event.source = aPos
    · rw [ha, rawSeed_aPos] at hsrc
      have htile : tile = tileA := Option.some.inj hsrc.symm
      subst tile
      by_cases hde : event.direction = east
      · left
        have hlabel : event.label = boundaryGlue := by
          rw [hde, tileA_east_port] at hport
          exact (Option.some.inj hport).symm
        exact ⟨Event.ext ha hde hlabel, by rw [← ha, ← hde]; exact hboundary⟩
      · by_cases hdn : event.direction = north
        · right; left
          have hlabel : event.label = chainGlue := by
            rw [hdn, tileA_north_port] at hport
            exact (Option.some.inj hport).symm
          exact ⟨Event.ext ha hdn hlabel,
            by rw [← ha, ← hdn]; exact hboundary⟩
        · simp [tileA, hde, hdn] at hport
    · by_cases hb : event.source = bPos
      · rw [hb, rawSeed_bPos] at hsrc
        have htile : tile = tileB := Option.some.inj hsrc.symm
        subst tile
        by_cases hde : event.direction = east
        · right; right; left
          have hlabel : event.label = boundaryGlue := by
            rw [hde, tileB_east_port] at hport
            exact (Option.some.inj hport).symm
          exact ⟨Event.ext hb hde hlabel,
            by rw [← hb, ← hde]; exact hboundary⟩
        · by_cases hds : event.direction = south
          · right; right; right
            have hlabel : event.label = chainGlue := by
              rw [hds, tileB_south_port] at hport
              exact (Option.some.inj hport).symm
            exact ⟨Event.ext hb hds hlabel,
              by rw [← hb, ← hds]; exact hboundary⟩
          · simp [tileB, hde, hds] at hport
      · rw [rawSeed_of_ne ha hb] at hsrc
        simp at hsrc
  · rintro (⟨rfl, hbd⟩ | ⟨rfl, hbd⟩ | ⟨rfl, hbd⟩ | ⟨rfl, hbd⟩)
    · exact ⟨tileA, system_seed_aPos, tileA_east_port, hbd⟩
    · exact ⟨tileA, system_seed_aPos, tileA_north_port, hbd⟩
    · exact ⟨tileB, system_seed_bPos, tileB_east_port, hbd⟩
    · exact ⟨tileB, system_seed_bPos, tileB_south_port, hbd⟩

/-- Required fact 3, base frame: the exact unordered seed interface of the
base window is the singleton `A`-east event.  `B`'s east face does not cross
row zero, and the two vertical seed ports never cross either window. -/
theorem seedEvents_window_eq :
    seedEvents system.seed system.seed_finite window = {aEastEvent} := by
  ext event
  rw [mem_seedEvents_system_iff, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, hbd⟩ | ⟨rfl, hbd⟩ | ⟨rfl, hbd⟩)
    · rfl
    · exact absurd ((based_mem_boundary_iff window aPos north).mp hbd)
        (by decide)
    · exact absurd ((based_mem_boundary_iff window bPos east).mp hbd)
        (by decide)
    · exact absurd ((based_mem_boundary_iff window bPos south).mp hbd)
        (by decide)
  · rintro rfl
    exact Or.inl ⟨rfl, aEast_mem_boundary⟩

/-- Required fact 3, shifted frame: the exact unordered seed interface of the
shifted window is the singleton `B`-east event. -/
theorem seedEvents_translated_window_eq :
    seedEvents system.seed system.seed_finite (window.translate shift) =
      {bEastEvent} := by
  ext event
  rw [mem_seedEvents_system_iff, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl, hbd⟩ | ⟨rfl, hbd⟩ | ⟨rfl, _⟩ | ⟨rfl, hbd⟩)
    · exact absurd
        ((based_mem_boundary_iff (window.translate shift) aPos east).mp hbd)
        (by decide)
    · exact absurd
        ((based_mem_boundary_iff (window.translate shift) aPos north).mp hbd)
        (by decide)
    · rfl
    · exact absurd
        ((based_mem_boundary_iff (window.translate shift) bPos south).mp hbd)
        (by decide)
  · rintro rfl
    exact Or.inr (Or.inr (Or.inl ⟨rfl, bEast_mem_translated_boundary⟩))

/-- Inversely translating `B`'s shifted-frame seed event yields exactly `A`'s
base-frame seed event.  With the opposite sign the source would land at
`![0, 2]`, so this identity fixes the translation orientation. -/
theorem bEastEvent_translate :
    bEastEvent.translate (-shift) = aEastEvent :=
  Event.ext neg_shift_translate_bPos rfl rfl

/-- Required fact 3, agreement: the two unordered time-zero interfaces are
exact translates of one another under the inverse shift. -/
theorem seed_events_agree :
    seedEvents system.seed system.seed_finite window =
      (seedEvents system.seed system.seed_finite
        (window.translate shift)).image (Event.translate (-shift)) := by
  rw [seedEvents_window_eq, seedEvents_translated_window_eq,
    Finset.image_singleton, bEastEvent_translate]

/-- The left placement emits its west boundary event. -/
theorem cLeftEvent_mem : cLeftEvent ∈ eventsOf window cLeftPos tileC :=
  (mem_eventsOf_iff window cLeftPos tileC cLeftEvent).mpr
    ⟨tileC_west_port, rfl, cLeftWest_mem_boundary⟩

/-- The right `C` placement emits its west boundary event in the shifted
window. -/
theorem cRightEvent_mem :
    cRightEvent ∈ eventsOf (window.translate shift) cRightPos tileC :=
  (mem_eventsOf_iff (window.translate shift) cRightPos tileC
    cRightEvent).mpr
    ⟨tileC_west_port, rfl, cRightWest_mem_translated_boundary⟩

/-- The `Y` placement is invisible to the shifted window: its only nonblank
port faces the already occupied interior of the true pocket. -/
theorem y_events_nil :
    eventsOf (window.translate shift) yPos tileY = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro event hevent
  rcases (mem_eventsOf_iff (window.translate shift) yPos tileY event).mp
      hevent with ⟨hport, hsource, hboundary⟩
  by_cases hd : event.direction = west
  · have hface : Geometry.Face.based yPos west ∈
        (window.translate shift).boundary := by
      rw [← hsource, ← hd]
      exact hboundary
    exact absurd
      ((based_mem_boundary_iff (window.translate shift) yPos west).mp hface)
      (by decide)
  · simp [tileY, hd] at hport

/-- The exact left movie: one atomic batch, `C`'s west boundary event. -/
theorem left_movie_eq :
    movieOf leftPlacements window = [batchOf window cLeftPos tileC] := by
  have hne : (batchOf window cLeftPos tileC).events.isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨cLeftEvent, cLeftEvent_mem⟩
  have hbatch : nonemptyBatchOf window cLeftPos tileC =
      some (batchOf window cLeftPos tileC) := by
    simp [nonemptyBatchOf, hne]
  simp [movieOf, leftPlacements, leftPlacement, hbatch]

/-- The exact right movie: one atomic batch from the shifted `C` placement;
the later `Y` placement contributes no batch at all. -/
theorem right_movie_eq :
    movieOf rightPlacements (window.translate shift) =
      [batchOf (window.translate shift) cRightPos tileC] := by
  have hne : (batchOf (window.translate shift) cRightPos tileC).events.isEmpty
      = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨cRightEvent, cRightEvent_mem⟩
  have hcbatch : nonemptyBatchOf (window.translate shift) cRightPos tileC =
      some (batchOf (window.translate shift) cRightPos tileC) := by
    simp [nonemptyBatchOf, hne]
  have hybatch : nonemptyBatchOf (window.translate shift) yPos tileY =
      none := by
    simp [nonemptyBatchOf, batchOf, y_events_nil]
  simp [movieOf, rightPlacements, cRightPlacement, yPlacement, hcbatch,
    hybatch]

/-- The right batch is exactly the shifted image of the left batch.  This is
proved by the event-generation covariance theorem at the correct shift; the
identity is false with the opposite sign. -/
theorem right_batch_eq_translate :
    batchOf (window.translate shift) cRightPos tileC =
      (batchOf window cLeftPos tileC).translate shift := by
  refine Batch.ext ?_ ?_
  · show cRightPos = Geometry.Position.translate shift cLeftPos
    exact shift_translate_cLeft.symm
  · show eventsOf (window.translate shift) cRightPos tileC =
      (eventsOf window cLeftPos tileC).map (Event.translate shift)
    rw [← shift_translate_cLeft]
    exact eventsOf_translate shift window cLeftPos tileC

/-- Required fact 4a: the two chronological placement movies agree under the
inverse shift, although the histories have different lengths. -/
theorem placement_movies_agree :
    movieOf leftPlacements window =
      Movies.translate (-shift)
        (movieOf rightPlacements (window.translate shift)) := by
  rw [left_movie_eq, right_movie_eq, right_batch_eq_translate]
  simp [Movies.translate]

/-- Required fact 4b: complete seeded-movie agreement.  The unordered
time-zero components agree by `seed_events_agree` and the chronological
components agree by `placement_movies_agree`; nothing is discharged by a
reflexive translation. -/
theorem seeded_movies_agree :
    seededMovieOf system leftPlacements window =
      (seededMovieOf system rightPlacements
        (window.translate shift)).translate (-shift) := by
  refine SeededMovie.ext ?_ ?_
  · rw [SeededMovie.translate_seed]
    exact seed_events_agree
  · rw [SeededMovie.translate_placements]
    exact placement_movies_agree

/-- Required fact 8a: both natural-frame conclusions of the complete finite
seeded Window Movie Lemma hold for this system, although `SeedBondClear`
fails in both frames.  Each hybrid is produced in its own anchored seed
frame. -/
theorem finite_seeded_window_movie_lemma_applies :
    (∃ first : system.State,
        system.FiniteProduces system.seedState first ∧
          first.1 = hybridRaw window shift leftFinal.1 rightFinal.1) ∧
      (∃ second : system.State,
        system.FiniteProduces system.seedState second ∧
          second.1 = hybridRaw (window.translate shift) (-shift)
            rightFinal.1 leftFinal.1) :=
  finiteSeededWindowMovieLemma system window shift leftRun rightRun
    seed_on_left_shore seed_on_translated_shore seeded_movies_agree

/-- Required fact 8b: the first hybrid holds `Y` at the witness cell
`(2,0)`: that cell lies on the true shore, so the hybrid reads the right
final at the inversely shifted cell `(2,1)`. -/
theorem firstHybrid_witnessPos : firstHybrid witnessPos = some tileY := by
  rw [firstHybrid,
    hybridRaw_of_true _ _ _ _ (show window witnessPos = true by decide)]
  show rightFinal.1 (witnessPos - (-shift)) = some tileY
  rw [show witnessPos - (-shift) = yPos by decide]
  exact rightFinal_yPos

/-- The first hybrid is not the left final: the left history never places a
tile at the witness cell. -/
theorem firstHybrid_ne_leftFinal : firstHybrid ≠ leftFinal.1 := by
  intro h
  have hcell := congrFun h witnessPos
  rw [firstHybrid_witnessPos, leftFinal_witness] at hcell
  contradiction

/-- The first hybrid is not the right final either: the right history's `Y`
sits at `(2,1)`, not at the witness cell.  With `firstHybrid_ne_leftFinal`,
the accepted splice output is a genuinely new assembly. -/
theorem firstHybrid_ne_rightFinal : firstHybrid ≠ rightFinal.1 := by
  intro h
  have hcell := congrFun h witnessPos
  rw [firstHybrid_witnessPos, rightFinal_witness] at hcell
  contradiction

end TranslatedSeedBoundary

end Counterexamples

end Movies

end Tile



end

-- source: Tile.Movies.SeededOmegaSplice
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

variable [DecidableEq Label]

/-- Complete seeded omega agreement is symmetric after reversing the
translation vector.  The chronological component reuses the clear-based
symmetry theorem; the time-zero component transports the `Finset` equality
through the bijective event translation. -/
theorem OmegaSeededMoviesAgreeUpToTranslation.symm
    (S : System d Label) {leftInitial rightInitial : S.State}
    {left : S.OmegaSequence leftInitial}
    {right : S.OmegaSequence rightInitial}
    {leftWindow rightWindow : Geometry.Window d}
    {translation : Geometry.Position d}
    (hagrees : OmegaSeededMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation) :
    OmegaSeededMoviesAgreeUpToTranslation S right left rightWindow leftWindow
      (-translation) := by
  refine ⟨hagrees.placements_agree.symm S, ?_⟩
  rw [hagrees.seed_eq, Finset.image_image]
  ext event
  simp [Function.comp_def]

namespace OmegaSynchronization

variable (S : System d Label)
  (left right : S.OmegaSequence S.seedState)
  (leftWindow rightWindow : Geometry.Window d)
  (translation : Geometry.Position d)

/-- The pointwise union of all seeded hybrid cursors is exactly the hybrid of
the two complete omega source results.  Productivity of both synchronized
stage indices supplies the cofinality that rules out a missing late-born tile
on either shore; no fairness premise is used. -/
theorem seededHybridCursorChain_limit_eq
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    (seededHybridCursorChain S left right leftWindow translation hagrees
      hseed hseedLeft hseedRight).limit =
        hybridRaw leftWindow translation (left.limitRaw S)
          (right.limitRaw S) := by
  apply omegaChain_limit_eq_hybridRaw_of_cofinal S left right leftWindow
    translation _
    (fun n => (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).leftIndex)
    (fun n => (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).rightIndex)
  · intro n
    exact (seededHybridCursors S left right leftWindow translation hagrees
      hseed hseedLeft hseedRight n).raw_eq
  · intro k
    exact ⟨k, (stages_indices_lower S left right leftWindow
      (leftWindow.translate translation) translation hagrees k).1⟩
  · intro k
    exact ⟨k, (stages_indices_lower S left right leftWindow
      (leftWindow.translate translation) translation hagrees k).2⟩

/-- The generic finite-block-chain union for seeded synchronized splicing is
exactly the intended hybrid of the two complete omega source assemblies. -/
theorem seededHybridBlockChain_limitRaw_eq
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    (seededHybridBlockChain S left right leftWindow translation hagrees hseed
      hseedLeft hseedRight).limitRaw =
        hybridRaw leftWindow translation (left.limitRaw S)
          (right.limitRaw S) := by
  exact seededHybridCursorChain_limit_eq S left right leftWindow translation
    hagrees hseed hseedLeft hseedRight

/-- One-sided time-zero-inclusive omega Window Movie Lemma.  Complete seeded
movie agreement produces a genuine finite-or-strict-omega production whose
result is exactly the hybrid of the two complete omega source assemblies in
the first window's seed-aligned frame.  Positive boundary bonds owned by
seed tiles are matched through the equal unordered time-zero interfaces
rather than excluded. -/
theorem omegaSeededWindowSplice
    (hagrees : OmegaSeededMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw leftWindow translation
          (left.limitRaw S) (right.limitRaw S) := by
  let chain := seededHybridBlockChain S left right leftWindow translation
    hagrees.placements_agree hagrees.seed_eq hseedLeft hseedRight
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact seededHybridBlockChain_limitRaw_eq S left right leftWindow translation
    hagrees.placements_agree hagrees.seed_eq hseedLeft hseedRight

/-- Mirror seeded omega splice in the translated window's natural coordinate
frame.  It is proved by swapping the two source histories and reversing the
translation; the finished production remains anchored at the fixed seed and
is never translated globally. -/
theorem omegaSeededWindowSplice_mirror
    (hagrees : OmegaSeededMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw (leftWindow.translate translation) (-translation)
          (right.limitRaw S) (left.limitRaw S) := by
  have hwindow : (leftWindow.translate translation).translate (-translation) =
      leftWindow := Geometry.Window.translate_neg translation leftWindow
  have hagreesMirror : OmegaSeededMoviesAgreeUpToTranslation S right left
      (leftWindow.translate translation)
      ((leftWindow.translate translation).translate (-translation))
      (-translation) := by
    rw [hwindow]
    exact hagrees.symm S
  have hseedMirror : S.seed.support ⊆
      ((leftWindow.translate translation).translate (-translation)).shore
        false := by
    rw [hwindow]
    exact hseedLeft
  exact omegaSeededWindowSplice S right left
    (leftWindow.translate translation) (-translation) hagreesMirror
      hseedRight hseedMirror

/-- Two-sided time-zero-inclusive omega Window Movie Lemma.  Under complete
seeded omega agreement, both seed-aligned hybrid limits are produced from the
anchored seed.  This removes every `SeedBondClear` hypothesis from the omega
Window Movie Lemma while covering finite multi-tile seeds whose boundary
bonds may be seed-owned. -/
theorem omegaSeededWindowMovieLemma
    (hagrees : OmegaSeededMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw leftWindow translation
            (left.limitRaw S) (right.limitRaw S)) ∧
      (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw (leftWindow.translate translation)
            (-translation) (right.limitRaw S) (left.limitRaw S)) := by
  exact ⟨omegaSeededWindowSplice S left right leftWindow translation hagrees
      hseedLeft hseedRight,
    omegaSeededWindowSplice_mirror S left right leftWindow translation
      hagrees hseedLeft hseedRight⟩

end OmegaSynchronization

end

end Movies

end Tile



end

-- source: Tile.Movies.SeededOmegaMixed
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

variable [DecidableEq Label]

/-- The union of the finite-left/omega-right seeded splice blocks is exactly
the hybrid of the finite final assembly and the omega limit.  A late
right-shore tile enters some boundary by finite birth and the cofinal stage
indices `start + n`; the fixed left shore is already complete at the first
boundary.  No fairness of the omega source is assumed. -/
theorem finiteLeftOmegaRightSeeded_limitRaw_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) :
    ((finiteLeftOmegaRightSeededSchedule S window translation leftRun right
      start hstable hseed hseedLeft hseedRight).toBlockChain S).limitRaw =
      hybridRaw window translation leftFinal.1 (right.limitRaw S) := by
  let schedule := finiteLeftOmegaRightSeededSchedule S window translation
    leftRun right start hstable hseed hseedLeft hseedRight
  let chain := schedule.toBlockChain S
  apply Configuration.IsSubconfiguration.antisymm
  · apply chain.toOmegaChain.limit_least
    intro n
    cases n with
    | zero =>
        change Configuration.IsSubconfiguration S.seed
          (hybridRaw window translation leftFinal.1 (right.limitRaw S))
        rw [← hybridRaw_seed window translation S.seed hseedLeft hseedRight]
        apply hybridRaw_mono
        · exact leftRun.isSubconfiguration S
        · have hrightSeed := right.stage_le_limitRaw S 0
          rw [right.start] at hrightSeed
          exact hrightSeed
    | succ n =>
        change Configuration.IsSubconfiguration
          (schedule.boundary S (n + 1)).1 _
        rw [schedule.boundary_raw S n]
        change Configuration.IsSubconfiguration
          (hybridRaw window translation leftFinal.1
            (right.state (start + n)).1)
          (hybridRaw window translation leftFinal.1 (right.limitRaw S))
        exact hybridRaw_mono
          (Configuration.isSubconfiguration_refl leftFinal.1)
          (right.stage_le_limitRaw S (start + n))
  · intro p tile htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile
        apply chain.toOmegaChain.stage_le_limit 1 p tile
        change (schedule.boundary S 1).1 p = some tile
        rw [schedule.boundary_raw S 0]
        exact (hybridRaw_of_false _ _ _ _ hside).trans htile
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile
        rcases (right.limitRaw_eq_some_iff S (p - (-translation)) tile).mp
            htile with ⟨k, hk⟩
        apply chain.toOmegaChain.stage_le_limit (k + 1) p tile
        change (schedule.boundary S (k + 1)).1 p = some tile
        rw [schedule.boundary_raw S k]
        change (hybridRaw window translation leftFinal.1
          (right.state (start + k)).1) p = some tile
        rw [hybridRaw_of_true _ _ _ _ hside]
        exact right.state_mono S (by omega) (p - (-translation)) tile hk

/-- The union of the omega-left/finite-right seeded splice blocks is exactly
the hybrid of the omega limit and the finite final assembly.  Finite birth on
the moving left shore meets the cofinal stage indices; the fixed right shore
is complete at the first boundary. -/
theorem omegaLeftFiniteRightSeeded_limitRaw_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) :
    ((omegaLeftFiniteRightSeededSchedule S window translation left rightRun
      start hstable hseed hseedLeft hseedRight).toBlockChain S).limitRaw =
      hybridRaw window translation (left.limitRaw S) rightFinal.1 := by
  let schedule := omegaLeftFiniteRightSeededSchedule S window translation left
    rightRun start hstable hseed hseedLeft hseedRight
  let chain := schedule.toBlockChain S
  apply Configuration.IsSubconfiguration.antisymm
  · apply chain.toOmegaChain.limit_least
    intro n
    cases n with
    | zero =>
        change Configuration.IsSubconfiguration S.seed
          (hybridRaw window translation (left.limitRaw S) rightFinal.1)
        rw [← hybridRaw_seed window translation S.seed hseedLeft hseedRight]
        apply hybridRaw_mono
        · have hleftSeed := left.stage_le_limitRaw S 0
          rw [left.start] at hleftSeed
          exact hleftSeed
        · exact rightRun.isSubconfiguration S
    | succ n =>
        change Configuration.IsSubconfiguration
          (schedule.boundary S (n + 1)).1 _
        rw [schedule.boundary_raw S n]
        change Configuration.IsSubconfiguration
          (hybridRaw window translation (left.state (start + n)).1
            rightFinal.1)
          (hybridRaw window translation (left.limitRaw S) rightFinal.1)
        exact hybridRaw_mono (left.stage_le_limitRaw S (start + n))
          (Configuration.isSubconfiguration_refl rightFinal.1)
  · intro p tile htile
    cases hside : window p with
    | false =>
        rw [hybridRaw_of_false _ _ _ _ hside] at htile
        rcases (left.limitRaw_eq_some_iff S p tile).mp htile with ⟨k, hk⟩
        apply chain.toOmegaChain.stage_le_limit (k + 1) p tile
        change (schedule.boundary S (k + 1)).1 p = some tile
        rw [schedule.boundary_raw S k]
        change (hybridRaw window translation (left.state (start + k)).1
          rightFinal.1) p = some tile
        rw [hybridRaw_of_false _ _ _ _ hside]
        exact left.state_mono S (by omega) p tile hk
    | true =>
        rw [hybridRaw_of_true _ _ _ _ hside] at htile
        apply chain.toOmegaChain.stage_le_limit 1 p tile
        change (schedule.boundary S 1).1 p = some tile
        rw [schedule.boundary_raw S 0]
        change (hybridRaw window translation (left.state start).1
          rightFinal.1) p = some tile
        exact (hybridRaw_of_true _ _ _ _ hside).trans htile

/-- One-sided mixed seeded Window Movie Lemma with a finite left source and
an omega right source.  Complete mixed seeded agreement produces the hybrid
of the finite final assembly and the omega limit in the base window's
seed-aligned frame, as a genuine finite-or-strict-omega production.  Seed
tiles may own positive boundary bonds; their mates are matched through the
equal unordered time-zero interfaces. -/
theorem finiteLeftOmegaRightSeededWindowSplice
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : MixedSeededMoviesAgreeUpToTranslation S leftPlacements window
      right (window.translate translation) translation) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw window translation leftFinal.1
          (right.limitRaw S) := by
  rcases hagrees.movie_eventually_eq with ⟨start, hstable⟩
  let schedule := finiteLeftOmegaRightSeededSchedule S window translation
    leftRun right start hstable hagrees.seed_eq hseedLeft hseedRight
  let chain := schedule.toBlockChain S
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact finiteLeftOmegaRightSeeded_limitRaw_eq S window translation leftRun
    right start hstable hagrees.seed_eq hseedLeft hseedRight

/-- One-sided mixed seeded Window Movie Lemma with an omega left source and a
finite right source.  The one agreement relation is instantiated with the
finite right source first and translation `-translation`; its seed component
is transported to the base window's frame by the explicit inverse-frame
theorem, not by a second relation. -/
theorem omegaLeftFiniteRightSeededWindowSplice
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : MixedSeededMoviesAgreeUpToTranslation S rightPlacements
      (window.translate translation) left window (-translation)) :
    ∃ finish : S.State,
      S.Produces S.seedState finish ∧
        finish.1 = hybridRaw window translation
          (left.limitRaw S) rightFinal.1 := by
  have hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)) :=
    seedEvents_image_translate_symm S.seed S.seed_finite
      (window.translate translation) window (-translation) hagrees.seed_eq
  rcases hagrees.movie_eventually_eq with ⟨start, hstable⟩
  let schedule := omegaLeftFiniteRightSeededSchedule S window translation left
    rightRun start hstable hseed hseedLeft hseedRight
  let chain := schedule.toBlockChain S
  rcases chain.exists_produces_limit with ⟨finish, hproduces, hlimit⟩
  refine ⟨finish, hproduces, hlimit.trans ?_⟩
  exact omegaLeftFiniteRightSeeded_limitRaw_eq S window translation left
    rightRun start hstable hseed hseedLeft hseedRight

/-- Two-sided mixed seeded Window Movie Lemma for a finite left source and an
omega right source.  The second hybrid is reconstructed afresh in the
translated window's own anchored seed frame by the opposite one-sided
theorem; no completed producible assembly is translated globally. -/
theorem finiteLeftOmegaRightSeededWindowMovieLemma
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : MixedSeededMoviesAgreeUpToTranslation S leftPlacements window
      right (window.translate translation) translation) :
    (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw window translation leftFinal.1
            (right.limitRaw S)) ∧
      (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw (window.translate translation) (-translation)
            (right.limitRaw S) leftFinal.1) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := Geometry.Window.translate_neg translation window
  have hagreesMirror : MixedSeededMoviesAgreeUpToTranslation S leftPlacements
      ((window.translate translation).translate (-translation)) right
      (window.translate translation) (-(-translation)) := by
    rw [hwindow, neg_neg]
    exact hagrees
  have hseedMirror : S.seed.support ⊆
      ((window.translate translation).translate (-translation)).shore
        false := by
    rw [hwindow]
    exact hseedLeft
  exact ⟨finiteLeftOmegaRightSeededWindowSplice S window translation leftRun
      right hseedLeft hseedRight hagrees,
    omegaLeftFiniteRightSeededWindowSplice S (window.translate translation)
      (-translation) right leftRun hseedRight hseedMirror hagreesMirror⟩

/-- Two-sided mixed seeded Window Movie Lemma for an omega left source and a
finite right source.  As in the preceding theorem, each natural coordinate
frame is seed anchored and receives its own verified production. -/
theorem omegaLeftFiniteRightSeededWindowMovieLemma
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : MixedSeededMoviesAgreeUpToTranslation S rightPlacements
      (window.translate translation) left window (-translation)) :
    (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw window translation
            (left.limitRaw S) rightFinal.1) ∧
      (∃ finish : S.State,
        S.Produces S.seedState finish ∧
          finish.1 = hybridRaw (window.translate translation) (-translation)
            rightFinal.1 (left.limitRaw S)) := by
  have hwindow : (window.translate translation).translate (-translation) =
      window := Geometry.Window.translate_neg translation window
  have hagreesMirror : MixedSeededMoviesAgreeUpToTranslation S rightPlacements
      (window.translate translation) left
      ((window.translate translation).translate (-translation))
      (-translation) := by
    rw [hwindow]
    exact hagrees
  have hseedMirror : S.seed.support ⊆
      ((window.translate translation).translate (-translation)).shore
        false := by
    rw [hwindow]
    exact hseedLeft
  exact ⟨omegaLeftFiniteRightSeededWindowSplice S window translation left
      rightRun hseedLeft hseedRight hagrees,
    finiteLeftOmegaRightSeededWindowSplice S (window.translate translation)
      (-translation) rightRun left hseedRight hseedMirror hagreesMirror⟩

end

end Movies

end Tile



end

-- source: Tile.Movies.SeededGeneral
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace SeededSource

end SeededSource

/-- **Complete finite-or-omega Window Movie Lemma, strongest repaired form.**

Long edition, Lemma 3.3 (p. 15): "Let `α⃗ = (α_i | 0 ≤ i < l)` and
`β⃗ = (β_i | 0 ≤ i < m)`, with `l, m ∈ ℤ⁺ ∪ {∞}`, be assembly sequences in `T`
with results `α` and `β`, respectively.  Let `w` be a window that partitions
`α` into two configurations `α_L` and `α_R`, and `w' = w + c` be a translation
of `w` that partitions `β` into two configurations `β_L` and `β_R`. [...]
Then if `M_{α,w} = M_{β,w'}`, it is the case that the following two
assemblies are also producible: (1) the assembly `α_L β'_R = α_L ∪ β'_R` and
(2) the assembly `β'_L α_R = β'_L ∪ α_R`, where `β'_L = β_L − c` and
`β'_R = β_R − c`."  Here `SeededSource` covers both finite and infinite `l, m`;
the second output is stated in `β`'s frame, `β_L ∪ (α_R + c)`, because the
printed `β'_L` moves the fixed seed (errata E1).

For any two finite or strict omega histories from the same anchored seed,
coherent whole-seed shores and complete translated movie agreement make both
natural-frame hybrids producible.  The proof is a four-way elimination on the
source histories and invokes the corresponding previously verified scheduler;
it does not translate a completed production.  This is a certified
reimplementation of published Lemma 3.1 (long-edition Lemma 3.3), whose second
output and merge pseudocode require the repairs documented in `ERRATA.md` P6
and P7. -/
theorem seededWindowMovieLemma_proof
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (left right : SeededSource S)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : SeededSourcesAgreeUpToTranslation S left right window
      translation) :
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            (right.resultRaw S) (left.resultRaw S) := by
  cases left with
  | finite leftFinal leftPlacements leftRun =>
      cases right with
      | finite rightFinal rightPlacements rightRun =>
          rcases finiteSeededWindowMovieLemma S window translation leftRun
              rightRun hseedLeft hseedRight hagrees with
            ⟨⟨first, hfirst, hfirstRaw⟩,
              ⟨second, hsecond, hsecondRaw⟩⟩
          exact
            ⟨⟨first, hfirst.toProduces S, hfirstRaw⟩,
              ⟨second, hsecond.toProduces S, hsecondRaw⟩⟩
      | omega rightRun =>
          simpa [SeededSource.resultRaw] using
            finiteLeftOmegaRightSeededWindowMovieLemma S window translation
              leftRun rightRun hseedLeft hseedRight hagrees
  | omega leftRun =>
      cases right with
      | finite rightFinal rightPlacements rightRun =>
          simpa [SeededSource.resultRaw] using
            omegaLeftFiniteRightSeededWindowMovieLemma S window translation
              leftRun rightRun hseedLeft hseedRight hagrees
      | omega rightRun =>
          simpa [SeededSource.resultRaw] using
            OmegaSynchronization.omegaSeededWindowMovieLemma S leftRun
              rightRun window translation hagrees hseedLeft hseedRight

end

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

namespace StepFamily

variable {α : Type*} {P : ℕ → List α}

end StepFamily

namespace StagedHistory

variable {S : System d Label} (history : StagedHistory S)

end StagedHistory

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

/-- Any omega run agrees with itself (seeded full movies, translation zero). -/
theorem omegaSeededMoviesAgree_refl {d : ℕ} {L : Type*} [DecidableEq L]
    (S : System d L) (r : S.OmegaSequence S.seedState)
    (w : Geometry.Window d) :
    SeededSourcesAgreeUpToTranslation S (.omega r) (.omega r) w 0 := by
  have hw : w.translate 0 = w := by
    funext p
    simp [Geometry.Window.translate]
  show OmegaSeededMoviesAgreeUpToTranslation S r r w (w.translate 0) 0
  refine ⟨?_, ?_⟩
  · intro candidate
    rw [hw, translate_zero_movie]
  · rw [hw, neg_zero]
    ext event
    simp

/-- **Lemma 3.3 on an infinite sequence.**  Both hybrids of the ray with
itself across `x ≥ 3` are producible. -/
theorem lineWindowMovieLemma :
    (∃ first : system.State,
        system.Produces system.seedState first ∧
          first.1 = hybridRaw window 0 (run.limitRaw system)
            (run.limitRaw system)) ∧
      ∃ second : system.State,
        system.Produces system.seedState second ∧
          second.1 = hybridRaw (window.translate 0) (-0)
            (run.limitRaw system) (run.limitRaw system) :=
  seededWindowMovieLemma_proof system window 0 (.omega run) (.omega run)
    seed_on_false_shore seed_on_false_shore_translate
    (omegaSeededMoviesAgree_refl system run window)

end OmegaExample

end Movies

end Tile



end

section
open Tile in
open Tile.Movies in
open Tile.ATAM in
theorem solution :
    ∀ {d : ℕ} {Label : Type*} [DecidableEq Label] (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (left right : SeededSource S)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : SeededSourcesAgreeUpToTranslation S left right window
      translation),
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            (right.resultRaw S) (left.resultRaw S) :=
  @Tile.Movies.seededWindowMovieLemma_proof
end
