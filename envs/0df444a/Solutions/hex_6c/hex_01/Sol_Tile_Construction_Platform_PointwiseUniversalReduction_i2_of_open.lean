-- Prove2me | solution 1 for Tile.Construction.Platform.PointwiseUniversalReduction.i2_of_open
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:26:16.33605+00:00
-- url     : https://prove2.me/submissions/40af8cc9-07db-45cc-8629-06106aaeaaba

import Definitions.hex_b5.hex_5e.Def_Tile_Simulation_CanonicalCoverage
import Definitions.hex_4c.hex_db.Def_Tile_Simulation_CanonicalEndgame
import Theorems.hex_78.hex_35.Thm_Tile_Construction_Passes_Cbp_InstalledContracts_installedHeaderFacts
import Theorems.hex_08.hex_0a.Thm_Tile_Construction_Transport_ReceiverGeometry_first_decode_legality
import Theorems.hex_cb.hex_2d.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_joint_sender_material
import Theorems.hex_d6.hex_14.Thm_Tile_Construction_Passes_Cbp_InstalledContracts_residueAbsorption
import Theorems.hex_eb.hex_06.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_colored_one_step
import Definitions.hex_cb.hex_e8.Def_Tile_Construction_Tower_Embedding
import Definitions.hex_ea.hex_68.Def_Tile_Construction_Platform_PointwiseUniversalReduction
import Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
import Theorems.hex_5c.hex_cb.Thm_Tile_Construction_Passes_Cbp_InstalledContracts_headerClosures
import Definitions.hex_95.hex_3b.Def_Tile_Construction_Passes_Cbp_RawCbpCorrect
import Theorems.hex_c2.hex_39.Thm_Tile_Construction_Invariant_CleanRoot_finite_clean_and_root_ownership
import Theorems.hex_15.hex_b4.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_relative_extension
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
import Theorems.hex_af.hex_1b.Thm_Tile_Construction_Platform_PointwiseUniversalReduction_finite_envelope_move
import Definitions.hex_07.hex_19.Def_Tile_Simulation_IntrinsicUniversality_part2
import Definitions.hex_35.hex_04.Def_Tile_ATAM_SingletonRoot_part2
import Definitions.hex_8a.hex_00.Def_Tile_Simulation_CanonicalRelabelTarget

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Connectivity
section

namespace Tile

namespace ATAM

/-- Temperature-one stability forces positive-bond connectivity.  The proof
colours a cell by reachability from one endpoint.  A disconnected endpoint
would produce a nontrivial cut, while every positive crossing of that cut
would extend the reachable component, a contradiction. -/
theorem bindingConnected_of_stable_one {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hstable : Stable 1 law assembly) :
    BindingConnected law assembly := by
  classical
  intro x hx y hy
  let edge := Geometry.RestrictedEdge (Bonded law assembly) assembly.support
  let side : Geometry.Window d := fun z =>
    decide (Relation.ReflTransGen edge x z)
  by_contra hxy
  have hxside : side x = true := by
    change decide (Relation.ReflTransGen edge x x) = true
    exact decide_eq_true Relation.ReflTransGen.refl
  have hyside : side y = false := by
    change ¬Relation.ReflTransGen edge x y at hxy
    change decide (Relation.ReflTransGen edge x y) = false
    exact decide_eq_false hxy
  have hcut : NontrivialCut assembly side :=
    ⟨⟨y, hy, hyside⟩, ⟨x, hx, hxside⟩⟩
  rcases hstable side hcut with ⟨edges, hedges, hweight⟩
  have hnonempty : edges.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hweight
    simp at hweight
  rcases hnonempty with ⟨f, hf⟩
  rcases hedges f hf with ⟨hfalse, htrue, hpositive⟩
  have hreachNeighbor : Relation.ReflTransGen edge x f.neighbor := by
    exact of_decide_eq_true htrue
  have hcell : f.cell ∈ assembly.support := by
    rcases exists_cell_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    simp [Configuration.support, htile]
  have hneighbor : f.neighbor ∈ assembly.support := by
    rcases exists_neighbor_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    simp [Configuration.support, htile]
  have hbonded : Bonded law assembly f.neighbor f.cell :=
    Bonded.symm ⟨f, rfl, rfl, hpositive⟩
  have hedge : edge f.neighbor f.cell := by
    exact ⟨hneighbor, hcell, hbonded⟩
  have hreachCell : Relation.ReflTransGen edge x f.cell :=
    hreachNeighbor.tail hedge
  have hcellTrue : side f.cell = true := by
    exact decide_eq_true hreachCell
  rw [hcellTrue] at hfalse
  contradiction

end ATAM

end Tile



end

-- source: Tile.Blocks.Clean
section

namespace Tile

namespace Blocks

namespace WithinOneFace

end WithinOneFace

/-- Membership in the executable neighborhood has exactly the abstract
same-or-face-adjacent meaning. -/
theorem mem_faceNeighborhood_iff {d : ℕ}
    (p q : Geometry.Position d) :
    p ∈ faceNeighborhood q ↔ WithinOneFace p q := by
  constructor
  · intro hp
    rcases Finset.mem_insert.mp hp with heq | hp
    · exact Or.inl heq
    · rcases Finset.mem_image.mp hp with ⟨direction, _, hdirection⟩
      apply Or.inr
      simpa [hdirection] using (Geometry.Adjacent.of_step q direction).symm
  · rintro (rfl | hadj)
    · exact Finset.mem_insert_self _ _
    · rcases hadj.symm with ⟨direction, hdirection⟩
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr
        ⟨direction, Finset.mem_univ _, hdirection.symm⟩

theorem mem_nearBlocks_iff {simulatorDim targetDim : ℕ}
    (slice : SliceEmbedding targetDim simulatorDim)
    (targetCells : Finset (Geometry.Position targetDim))
    (p : Geometry.Position simulatorDim) :
    p ∈ nearBlocks slice targetCells ↔
      ∃ q ∈ targetCells, WithinOneFace p (slice.embed q) := by
  simp only [nearBlocks, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hp⟩
    exact ⟨q, hq, (mem_faceNeighborhood_iff p (slice.embed q)).mp hp⟩
  · rintro ⟨q, hq, hp⟩
    exact ⟨q, hq, (mem_faceNeighborhood_iff p (slice.embed q)).mpr hp⟩

/-- Clean mapping to a finite represented support forces the entire simulator
configuration to be finite.  The proof first bounds occupied macroblocks by a
finite full-grid face neighborhood and then expands each finite macroblock.
This is the drawing-free finiteness argument used when an omega production has
a finite decoded image. -/
theorem finite_support_of_mapsCleanlyTo
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    (htarget : target.support.Finite) : simulator.support.Finite := by
  classical
  rcases hclean with horigin | hregular
  · apply (cells scale (Geometry.Position.origin :
        Geometry.Position simulatorDim)).finite_toSet.subset
    intro cell hcell
    have hoccupied :
        OccupiedBlock scale simulator (blockIndex scale cell) :=
      (occupiedBlock_iff_exists_physical simulator
        (blockIndex scale cell)).mpr
        ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl,
          hcell⟩
    have hindex := horigin (blockIndex scale cell) hoccupied
    exact (mem_cells_iff scale Geometry.Position.origin cell).mpr hindex
  · let targetCells : Finset (Geometry.Position targetDim) := htarget.toFinset
    let macroblocks : Finset (Geometry.Position simulatorDim) :=
      nearBlocks slice targetCells
    let region : Finset (Geometry.Position simulatorDim) :=
      physicalCells scale macroblocks
    apply region.finite_toSet.subset
    intro cell hcell
    have hoccupied :
        OccupiedBlock scale simulator (blockIndex scale cell) :=
      (occupiedBlock_iff_exists_physical simulator
        (blockIndex scale cell)).mpr
        ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl,
          hcell⟩
    rcases hregular (blockIndex scale cell) hoccupied with
      ⟨q, hq, hface⟩
    have hqFinite : q ∈ targetCells := by
      simpa [targetCells] using hq
    have hblock : blockIndex scale cell ∈ macroblocks := by
      exact (mem_nearBlocks_iff slice targetCells _).mpr
        ⟨q, hqFinite, hface⟩
    exact (mem_physicalCells_iff scale macroblocks cell).mpr
      ⟨blockIndex scale cell, hblock,
        (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl⟩

end Blocks

end Tile



end

-- source: Tile.ATAM.Replay
section

namespace Tile

namespace ATAM

/-- A positive binding-graph edge together with the endpoint tile values is
exactly an oriented positive replay step from the second endpoint back to the
first.  This removes a recurring diagram-level orientation conversion from
later replay arguments. -/
theorem PositiveRouteStep.of_bonded {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState}
    {parentPosition childPosition : Geometry.Position d}
    {parentTile childTile : TileType d PortState}
    (hparent : assembly parentPosition = some parentTile)
    (hchild : assembly childPosition = some childTile)
    (hbonded : Bonded law assembly parentPosition childPosition) :
    PositiveRouteStep law (parentPosition, parentTile)
      (childPosition, childTile) := by
  rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
  refine ⟨face.direction.opposite, ?_, ?_⟩
  · rw [← hneighbor, ← hcell]
    exact face.mate_neighbor
  · unfold PositiveBond faceStrength at hpositive
    rw [hcell, hneighbor, hparent, hchild] at hpositive
    rw [bondStrength_reverse]
    exact hpositive

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end System

end ATAM

end Tile



end

-- source: Tile.Simulation.Productions
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end System

end ATAM

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

namespace EquivalentProductions

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

/-- Terminal-image equality maps every terminal simulator result to a
terminal target result. -/
theorem terminal_sound (h : EquivalentProductions R slice simulator target)
    {source : simulator.State} (hsource : simulator.Producible source)
    (hterminal : simulator.Terminal source) :
    target.RawTerminal (R.represented slice source.1) := by
  have hmem : R.represented slice source.1 ∈
      representedTerminal R slice simulator :=
    ⟨source, hsource, hterminal, rfl⟩
  rw [h.terminal_images] at hmem
  exact hmem

end EquivalentProductions

end Simulation

end Tile



end

-- source: Tile.ATAM.Reseed
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Reseed

variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

@[simp]
theorem toOriginalState_seedState :
    toOriginalState S newSeed hfinite
      (S.reseed newSeed hfinite).seedState = newSeed := by
  apply Subtype.ext
  rfl

@[simp]
theorem ofOriginalState_newSeed :
    ofOriginalState S newSeed hfinite newSeed =
      (S.reseed newSeed hfinite).seedState := by
  apply Subtype.ext
  rfl

/-- Transport a finite production of the reseeded system to the original
system without changing any raw assembly. -/
theorem finiteProduces_toOriginal
    {before after : (S.reseed newSeed hfinite).State}
    (h : (S.reseed newSeed hfinite).FiniteProduces before after) :
    S.FiniteProduces (toOriginalState S newSeed hfinite before)
      (toOriginalState S newSeed hfinite after) := by
  change Relation.ReflTransGen (S.reseed newSeed hfinite).OneStep before after at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail middle finish hprefix hstep ih =>
      exact ih.tail ((oneStep_iff S newSeed hfinite middle finish).mp hstep)

/-- Transport an original finite production into the reseeded system. -/
theorem finiteProduces_ofOriginal
    {before after : S.State} (h : S.FiniteProduces before after) :
    (S.reseed newSeed hfinite).FiniteProduces
      (ofOriginalState S newSeed hfinite before)
      (ofOriginalState S newSeed hfinite after) := by
  change Relation.ReflTransGen S.OneStep before after at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail middle finish hprefix hstep ih =>
      exact ih.tail
        ((oneStep_ofOriginalState_iff S newSeed hfinite middle finish).mpr hstep)

@[simp]
theorem omegaToOriginal_state_val
    {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) (n : ℕ) :
    ((omegaToOriginal S newSeed hfinite run).state n).1 = (run.state n).1 := rfl

@[simp]
theorem omegaOfOriginal_state_val {initial : S.State}
    (run : S.OmegaSequence initial) (n : ℕ) :
    ((omegaOfOriginal S newSeed hfinite run).state n).1 = (run.state n).1 := rfl

/-- Transporting an omega trajectory to the original system preserves its
pointwise-union raw result. -/
theorem omegaToOriginal_limitRaw
    {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) :
    (omegaToOriginal S newSeed hfinite run).limitRaw S =
      run.limitRaw (S.reseed newSeed hfinite) := rfl

/-- Transporting an original omega trajectory into the reseeded system
preserves its pointwise-union raw result. -/
theorem omegaOfOriginal_limitRaw {initial : S.State}
    (run : S.OmegaSequence initial) :
    (omegaOfOriginal S newSeed hfinite run).limitRaw
        (S.reseed newSeed hfinite) = run.limitRaw S := rfl

/-- The legal limit state commutes with transport to the original system. -/
theorem omegaToOriginal_limitState
    {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) :
    toOriginalState S newSeed hfinite
        (run.limitState (S.reseed newSeed hfinite)) =
      (omegaToOriginal S newSeed hfinite run).limitState S := by
  apply Subtype.ext
  exact (omegaToOriginal_limitRaw S newSeed hfinite run).symm

/-- The legal limit state commutes with transport into the reseeded system. -/
theorem omegaOfOriginal_limitState {initial : S.State}
    (run : S.OmegaSequence initial) :
    ofOriginalState S newSeed hfinite (run.limitState S) =
      (omegaOfOriginal S newSeed hfinite run).limitState
        (S.reseed newSeed hfinite) := by
  apply Subtype.ext
  exact (omegaOfOriginal_limitRaw S newSeed hfinite run).symm

/-- Transport an omega production of the reseeded system to the original
system. -/
theorem omegaProduces_toOriginal
    {before after : (S.reseed newSeed hfinite).State}
    (h : (S.reseed newSeed hfinite).OmegaProduces before after) :
    S.OmegaProduces (toOriginalState S newSeed hfinite before)
      (toOriginalState S newSeed hfinite after) := by
  rcases h with ⟨run, hfinish⟩
  refine ⟨omegaToOriginal S newSeed hfinite run, ?_⟩
  calc
    (omegaToOriginal S newSeed hfinite run).limitState S =
        toOriginalState S newSeed hfinite
          (run.limitState (S.reseed newSeed hfinite)) :=
      (omegaToOriginal_limitState S newSeed hfinite run).symm
    _ = toOriginalState S newSeed hfinite after :=
      congrArg (toOriginalState S newSeed hfinite) hfinish

/-- Transport an original omega production into the reseeded system. -/
theorem omegaProduces_ofOriginal {before after : S.State}
    (h : S.OmegaProduces before after) :
    (S.reseed newSeed hfinite).OmegaProduces
      (ofOriginalState S newSeed hfinite before)
      (ofOriginalState S newSeed hfinite after) := by
  rcases h with ⟨run, hfinish⟩
  refine ⟨omegaOfOriginal S newSeed hfinite run, ?_⟩
  calc
    (omegaOfOriginal S newSeed hfinite run).limitState
          (S.reseed newSeed hfinite) =
        ofOriginalState S newSeed hfinite (run.limitState S) :=
      (omegaOfOriginal_limitState S newSeed hfinite run).symm
    _ = ofOriginalState S newSeed hfinite after :=
      congrArg (ofOriginalState S newSeed hfinite) hfinish

/-- Finite-or-omega production is invariant under transport from the reseeded
system to the original system. -/
theorem produces_toOriginal
    {before after : (S.reseed newSeed hfinite).State}
    (h : (S.reseed newSeed hfinite).Produces before after) :
    S.Produces (toOriginalState S newSeed hfinite before)
      (toOriginalState S newSeed hfinite after) := by
  rcases h with hfiniteRun | homega
  · exact Or.inl (finiteProduces_toOriginal S newSeed hfinite hfiniteRun)
  · exact Or.inr (omegaProduces_toOriginal S newSeed hfinite homega)

/-- Finite-or-omega production is invariant under transport into the reseeded
system. -/
theorem produces_ofOriginal {before after : S.State}
    (h : S.Produces before after) :
    (S.reseed newSeed hfinite).Produces
      (ofOriginalState S newSeed hfinite before)
      (ofOriginalState S newSeed hfinite after) := by
  rcases h with hfiniteRun | homega
  · exact Or.inl (finiteProduces_ofOriginal S newSeed hfinite hfiniteRun)
  · exact Or.inr (omegaProduces_ofOriginal S newSeed hfinite homega)

/-- A state is producible after reseeding exactly when its original-system
image is producible from the new seed. -/
theorem producible_iff_tailProduces
    (state : (S.reseed newSeed hfinite).State) :
    (S.reseed newSeed hfinite).Producible state ↔
      S.Produces newSeed (toOriginalState S newSeed hfinite state) := by
  constructor
  · intro h
    simpa using produces_toOriginal S newSeed hfinite h
  · intro h
    have htransport := produces_ofOriginal S newSeed hfinite h
    change (S.reseed newSeed hfinite).Produces
      (S.reseed newSeed hfinite).seedState state
    simpa using htransport

/-- Terminality is unchanged by reseeding because the local attachment
relation and inventory are unchanged. -/
theorem terminal_iff (state : (S.reseed newSeed hfinite).State) :
    (S.reseed newSeed hfinite).Terminal state ↔
      S.Terminal (toOriginalState S newSeed hfinite state) := by
  rw [(S.reseed newSeed hfinite).terminal_iff_no_canAttach,
    S.terminal_iff_no_canAttach]
  constructor
  · intro h p tile hattach
    exact h p tile ((canAttach_iff S newSeed hfinite state p tile).mpr hattach)
  · intro h p tile hattach
    exact h p tile ((canAttach_iff S newSeed hfinite state p tile).mp hattach)

end Reseed

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.SingletonRoot
section

namespace Tile

namespace ATAM

namespace System

namespace SingletonRoot

variable {d : ℕ} {Label : Type*}

variable [DecidableEq Label]

omit [DecidableEq Label] in
theorem exists_value_of_mem_support
    {assembly : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    (hp : p ∈ assembly.support) :
    ∃ tile, assembly p = some tile := by
  cases hvalue : assembly p with
  | none => exact (hp hvalue).elim
  | some tile => exact ⟨tile, rfl⟩

theorem grow_along_binding_path
    (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hrootSeed : T.seed root = some rootTile)
    {current : T.State}
    (hrootCurrent : current.1 root = some rootTile)
    (hcurrentSeed : Configuration.IsSubconfiguration current.1 T.seed)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hpSeed : T.seed p = some tile)
    (hpath : Relation.ReflTransGen
      (Geometry.RestrictedEdge (Bonded T.glue.interactionLaw T.seed)
        T.seed.support) root p) :
    ∃ finish : T.State,
      T.FiniteProduces current finish ∧
        Configuration.IsSubconfiguration finish.1 T.seed ∧
          finish.1 p = some tile := by
  induction hpath generalizing current tile with
  | refl =>
      have htile : rootTile = tile :=
        Configuration.value_unique hrootSeed hpSeed
      subst tile
      exact ⟨current, Relation.ReflTransGen.refl, hcurrentSeed, hrootCurrent⟩
  | @tail middle endpoint hprefix hedge ih =>
      rcases exists_value_of_mem_support hedge.1 with
        ⟨middleTile, hmiddleSeed⟩
      rcases ih hrootCurrent hcurrentSeed hmiddleSeed with
        ⟨reached, hcurrentReached, hreachedSeed, hmiddleReached⟩
      cases hendpointReached : reached.1 endpoint with
      | none =>
          have hroute : PositiveRouteStep T.glue.interactionLaw
              (middle, middleTile) (endpoint, tile) :=
            PositiveRouteStep.of_bonded hmiddleSeed hpSeed hedge.2.2
          have hattach : T.CanAttach reached endpoint tile :=
            CanAttach.of_positiveRouteStep T htemperature reached
              (parent := (middle, middleTile)) (child := (endpoint, tile))
              hmiddleReached (T.seed_usesOnly endpoint tile hpSeed)
              hendpointReached hroute
          let finish := T.attachState reached endpoint tile hattach
          have hreachedFinish : T.OneStep reached finish :=
            T.canAttach_oneStep reached endpoint tile hattach
          have hfinishSeed :
              Configuration.IsSubconfiguration finish.1 T.seed := by
            rw [T.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hreachedSeed endpoint tile hpSeed
          have hfinishEndpoint : finish.1 endpoint = some tile := by
            rw [T.attachState_val]
            exact Configuration.place_same reached.1 endpoint tile
          exact ⟨finish, hcurrentReached.tail hreachedFinish,
            hfinishSeed, hfinishEndpoint⟩
      | some existing =>
          have hseedExisting : T.seed endpoint = some existing :=
            hreachedSeed endpoint existing hendpointReached
          have hexisting : existing = tile :=
            Configuration.value_unique hseedExisting hpSeed
          subst existing
          exact ⟨reached, hcurrentReached, hreachedSeed, hendpointReached⟩

theorem grow_finite_seed_subset
    (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hrootSeed : T.seed root = some rootTile)
    (hconnected : BindingConnected T.glue.interactionLaw T.seed)
    (points : Finset (Geometry.Position d))
    (hpoints : ∀ p ∈ points, p ∈ T.seed.support)
    {current : T.State}
    (hrootCurrent : current.1 root = some rootTile)
    (hcurrentSeed : Configuration.IsSubconfiguration current.1 T.seed) :
    ∃ finish : T.State,
      T.FiniteProduces current finish ∧
        Configuration.IsSubconfiguration finish.1 T.seed ∧
          ∀ p ∈ points, finish.1 p = T.seed p := by
  induction points using Finset.induction_on generalizing current with
  | empty =>
      exact ⟨current, Relation.ReflTransGen.refl, hcurrentSeed, by simp⟩
  | @insert p points hp ih =>
      have hpSupport : p ∈ T.seed.support := hpoints p (Finset.mem_insert_self _ _)
      have hrestSupport : ∀ q ∈ points, q ∈ T.seed.support := by
        intro q hq
        exact hpoints q (Finset.mem_insert_of_mem hq)
      rcases ih hrestSupport hrootCurrent hcurrentSeed with
        ⟨middle, hcurrentMiddle, hmiddleSeed, hmiddleCovers⟩
      have hrootMiddle : middle.1 root = some rootTile :=
        hcurrentMiddle.isSubconfiguration T root rootTile hrootCurrent
      rcases exists_value_of_mem_support hpSupport with ⟨tile, hpSeed⟩
      have hrootSupport : root ∈ T.seed.support := by
        simp [Configuration.support, hrootSeed]
      have hpath := hconnected hrootSupport hpSupport
      rcases grow_along_binding_path T htemperature hrootSeed hrootMiddle
          hmiddleSeed hpSeed hpath with
        ⟨finish, hmiddleFinish, hfinishSeed, hfinishP⟩
      have hmiddleLeFinish := hmiddleFinish.isSubconfiguration T
      refine ⟨finish, hcurrentMiddle.trans hmiddleFinish, hfinishSeed, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hfinishP.trans hpSeed.symm
      · have hmiddleQ := hmiddleCovers q hq
        cases hmiddleValue : middle.1 q with
        | none =>
            have hseedNone : T.seed q = none := hmiddleQ.symm.trans hmiddleValue
            exact (hrestSupport q hq hseedNone).elim
        | some existing =>
            calc
              finish.1 q = some existing :=
                hmiddleLeFinish q existing hmiddleValue
              _ = middle.1 q := hmiddleValue.symm
              _ = T.seed q := hmiddleQ

/-- Any occupied seed tile of a finite stable temperature-one system can serve
as a singleton start from which the complete original seed is finitely grown.
No producibility premise is assumed: the history is derived from stability,
positive bonds, and finite support. -/
theorem finiteProduces_seed (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    T.FiniteProduces (state T htemperature hroot) T.seedState := by
  have hstableOne : Stable 1 T.glue.interactionLaw T.seed := by
    unfold TemperatureOne at htemperature
    simpa only [htemperature] using T.seed_stable
  have hconnected : BindingConnected T.glue.interactionLaw T.seed :=
    bindingConnected_of_stable_one hstableOne
  let points : Finset (Geometry.Position d) := T.seed_finite.toFinset
  have hpoints : ∀ p ∈ points, p ∈ T.seed.support := by
    intro p hp
    simpa [points] using hp
  have hrootState :
      (state T htemperature hroot).1 root = some rootTile := by
    rw [state_val, raw_root]
  have hrootLeSeed : Configuration.IsSubconfiguration
      (state T htemperature hroot).1 T.seed := by
    rw [state_val]
    exact raw_le_seed T hroot
  rcases grow_finite_seed_subset T htemperature hroot hconnected points
      hpoints hrootState hrootLeSeed with
    ⟨finish, hproduce, hfinishSeed, hcovered⟩
  have hseedFinish : Configuration.IsSubconfiguration T.seed finish.1 := by
    intro p tile hp
    have hpSupport : p ∈ T.seed.support := by
      simp [Configuration.support, hp]
    have hpPoints : p ∈ points := by
      simpa [points] using hpSupport
    exact (hcovered p hpPoints).trans hp
  have hfinish : finish = T.seedState := by
    apply Subtype.ext
    exact hfinishSeed.antisymm hseedFinish
  simpa [hfinish] using hproduce

/-- Singleton rooting preserves the original glue physics definitionally. -/
@[simp]
theorem system_glue (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).glue = T.glue := rfl

/-- Singleton rooting preserves the original finite tile inventory
definitionally. -/
@[simp]
theorem system_tileSet (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).tileSet = T.tileSet := rfl

/-- Singleton rooting preserves the original temperature definitionally. -/
@[simp]
theorem system_temperature (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).temperature = T.temperature := rfl

/-- The new distinguished seed is literally the advertised singleton raw
assembly. -/
@[simp]
theorem system_seed (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).seed = raw root rootTile := rfl

/-- The singleton-rooted system remains at temperature one. -/
theorem system_temperatureOne (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).TemperatureOne := by
  exact htemperature

/-- The singleton-root state equivalence leaves every raw assembly unchanged. -/
@[simp]
theorem stateEquiv_apply_val (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile)
    (assembly : (system T htemperature hroot).State) :
    (stateEquiv T htemperature hroot assembly).1 = assembly.1 := rfl

/-- Transporting the original seed state does not alter its raw assembly. -/
@[simp]
theorem originalSeedState_val (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (originalSeedState T htemperature hroot).1 = T.seed := rfl

/-- Reseeding the singleton-rooted presentation at the transported original
seed recovers the original system exactly.  The equality includes the glue
law, inventory, temperature, and raw seed; proof fields are identified by
proof irrelevance. -/
theorem reseed_originalSeed_eq (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile)
    (hfinite :
      (originalSeedState T htemperature hroot).1.support.Finite) :
    (system T htemperature hroot).reseed
      (originalSeedState T htemperature hroot) hfinite = T := by
  cases T
  rfl

/-- The singleton-rooted system finitely produces the transported original
seed state. -/
theorem system_finiteProduces_originalSeed (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).FiniteProduces
      (system T htemperature hroot).seedState
      (originalSeedState T htemperature hroot) := by
  have htransport := Reseed.finiteProduces_ofOriginal T
    (state T htemperature hroot) (state_finite T htemperature hroot)
    (finiteProduces_seed T htemperature hroot)
  simpa [system, originalSeedState] using htransport

/-- Every finite temperature-one seed admits a singleton-rooted presentation
with identical physics and a finite history reconstructing the original seed.
The final equality is raw assembly equality, not merely support equality. -/
theorem exists_singleton_rooting (T : System d Label)
    (htemperature : T.TemperatureOne) :
    ∃ (root : Geometry.Position d)
        (rootTile : TileType d (GluePort Label))
        (hroot : T.seed root = some rootTile),
      let U := system T htemperature hroot
      let target := originalSeedState T htemperature hroot
      U.glue = T.glue ∧
        U.tileSet = T.tileSet ∧
          U.temperature = T.temperature ∧
            U.seed.support = {root} ∧
              target.1 = T.seed ∧
                U.FiniteProduces U.seedState target := by
  rcases T.seed_isAssembly.nonempty with ⟨root, hrootSupport⟩
  rcases exists_value_of_mem_support hrootSupport with ⟨rootTile, hroot⟩
  refine ⟨root, rootTile, hroot, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · rw [system_seed, raw_support]
  · exact system_finiteProduces_originalSeed T htemperature hroot

end SingletonRoot

end System

end ATAM

end Tile



end

-- source: Tile.Simulation.Reseed
section

namespace Tile

namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- Replacing the seed preserves membership in a fixed tile platform because
the glue physics, inventory, and temperature are definitionally unchanged. -/
theorem TilePlatform.ProgramsAt.reseed
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ} {simulator : System simulatorDim SimulatorLabel}
    (programmed : platform.ProgramsAt temperature simulator)
    (newSeed : simulator.State) (hfinite : newSeed.1.support.Finite) :
    platform.ProgramsAt temperature (simulator.reseed newSeed hfinite) where
  glue_eq := programmed.glue_eq
  tileSet_eq := programmed.tileSet_eq
  temperature_eq := programmed.temperature_eq

namespace CanonicalTailBasis

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {alpha : target.State} {source : simulator.State}

/-- Clean mapping to the finite proposed target seed forces the proposed
simulator seed itself to have finite physical support. -/
theorem source_finite
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (halphaFinite : alpha.1.support.Finite) : source.1.support.Finite := by
  have hclean := hsimulates.equivalentProductions.clean source
    basis.source_producible
  unfold Blocks.Representation.MapsCleanly at hclean
  rw [basis.source_decodes] at hclean
  exact Blocks.finite_support_of_mapsCleanlyTo hclean halphaFinite

/-- The producible raw images of the reseeded simulator are exactly the
producible raw assemblies of the reseeded target. -/
theorem producible_images_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (halphaFinite : alpha.1.support.Finite)
    (hsourceFinite : source.1.support.Finite) :
    representedProducible R slice
        (simulator.reseed source hsourceFinite) =
      (target.reseed alpha halphaFinite).producibleAssemblies := by
  ext raw
  constructor
  · rintro ⟨state, hstate, hraw⟩
    let originalState := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state
    have htail : simulator.Produces source originalState :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        simulator source hsourceFinite state).mp hstate
    have hstateOriginal : simulator.Producible originalState :=
      basis.source_producible.trans simulator htail
    have htargetRaw := hsimulates.follows basis.source_producible
      hstateOriginal htail
    rcases htargetRaw with
      ⟨before, after, hbeforeRaw, hafterRaw, hbeforeAfter⟩
    have hbeforeEq : before = alpha := by
      apply Subtype.ext
      exact hbeforeRaw.trans basis.source_decodes
    subst before
    let targetState := ATAM.System.Reseed.ofOriginalState
      target alpha halphaFinite after
    have htargetTail : (target.reseed alpha halphaFinite).Producible
        targetState := by
      rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact hbeforeAfter
    refine ⟨targetState, htargetTail, ?_⟩
    change after.1 = raw
    exact hafterRaw.trans hraw
  · rintro ⟨targetState, htargetState, hraw⟩
    let beta := ATAM.System.Reseed.toOriginalState
      target alpha halphaFinite targetState
    have halphaBeta : target.Produces alpha beta :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        target alpha halphaFinite targetState).mp htargetState
    have halphaRefl : target.Produces alpha alpha :=
      ATAM.System.FiniteProduces.toProduces target
        (target.dynamics.produces_refl alpha)
    rcases basis.forward halphaRefl halphaBeta source basis.root_mem with
      ⟨finish, hfinishMem, _hsourceFinish⟩
    have htyped := basis.typed halphaBeta finish hfinishMem
    let finishState := ATAM.System.Reseed.ofOriginalState
      simulator source hsourceFinite finish
    have hfinishTail : (simulator.reseed source hsourceFinite).Producible
        finishState := by
      rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact htyped.1
    refine ⟨finishState, hfinishTail, ?_⟩
    change R.represented slice finish.1 = raw
    exact htyped.2.trans hraw

/-- Every state producible after reseeding remains cleanly mapped, because it
is an originally producible tail descendant of the canonical source. -/
theorem clean_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (hsourceFinite : source.1.support.Finite)
    (state : (simulator.reseed source hsourceFinite).State)
    (hstate : (simulator.reseed source hsourceFinite).Producible state) :
    R.MapsCleanly slice state.1 := by
  let originalState := ATAM.System.Reseed.toOriginalState
    simulator source hsourceFinite state
  have htail : simulator.Produces source originalState :=
    (ATAM.System.Reseed.producible_iff_tailProduces
      simulator source hsourceFinite state).mp hstate
  have hproducible : simulator.Producible originalState :=
    basis.source_producible.trans simulator htail
  exact hsimulates.equivalentProductions.clean originalState hproducible

/-- The follows clause restricts to the two tail systems: transport the
simulator transition to the original system, apply the old clause, and
transport its target witnesses back. -/
theorem follows_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (halphaFinite : alpha.1.support.Finite)
    (hsourceFinite : source.1.support.Finite) :
    Follows R slice (simulator.reseed source hsourceFinite)
      (target.reseed alpha halphaFinite) := by
  intro before after hbefore hafter hbeforeAfter
  let originalBefore := ATAM.System.Reseed.toOriginalState
    simulator source hsourceFinite before
  let originalAfter := ATAM.System.Reseed.toOriginalState
    simulator source hsourceFinite after
  have hsourceBefore : simulator.Produces source originalBefore :=
    (ATAM.System.Reseed.producible_iff_tailProduces
      simulator source hsourceFinite before).mp hbefore
  have hsourceAfter : simulator.Produces source originalAfter :=
    (ATAM.System.Reseed.producible_iff_tailProduces
      simulator source hsourceFinite after).mp hafter
  have hbeforeOriginal : simulator.Producible originalBefore :=
    basis.source_producible.trans simulator hsourceBefore
  have hafterOriginal : simulator.Producible originalAfter :=
    basis.source_producible.trans simulator hsourceAfter
  have hstepOriginal : simulator.Produces originalBefore originalAfter :=
    ATAM.System.Reseed.produces_toOriginal
      simulator source hsourceFinite hbeforeAfter
  rcases hsimulates.follows hbeforeOriginal hafterOriginal hstepOriginal with
    ⟨targetBefore, targetAfter, htargetBefore, htargetAfter, htargetStep⟩
  let tailBefore := ATAM.System.Reseed.ofOriginalState
    target alpha halphaFinite targetBefore
  let tailAfter := ATAM.System.Reseed.ofOriginalState
    target alpha halphaFinite targetAfter
  refine ⟨tailBefore, tailAfter, ?_, ?_, ?_⟩
  · exact htargetBefore
  · exact htargetAfter
  · exact ATAM.System.Reseed.produces_ofOriginal
      target alpha halphaFinite htargetStep

/-- A canonical tail basis supplies the complete models clause for the two
reseeded systems.  Representatives are transported states whose original
images belong to the structural relative fiber; the cofinal direction is
therefore `core -> realization`, exactly as in Definition 2.3. -/
theorem models_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (halphaFinite : alpha.1.support.Finite)
    (hsourceFinite : source.1.support.Finite) :
    Models R slice (simulator.reseed source hsourceFinite)
      (target.reseed alpha halphaFinite) := by
  apply (models_iff_cofinalModels R slice
    (simulator.reseed source hsourceFinite)
    (target.reseed alpha halphaFinite)).mpr
  intro targetState htargetState
  let beta := ATAM.System.Reseed.toOriginalState
    target alpha halphaFinite targetState
  have halphaBeta : target.Produces alpha beta :=
    (ATAM.System.Reseed.producible_iff_tailProduces
      target alpha halphaFinite targetState).mp htargetState
  refine ⟨{
    reps := {state | ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state ∈ basis.reps beta}
    typed := ?_
    forward := ?_
    cofinal := ?_ }⟩
  · intro state hstate
    let originalState := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state
    have htyped := basis.typed halphaBeta originalState hstate
    constructor
    · rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact htyped.1
    · exact htyped.2
  · intro gamma hgammaProducible hbetaGamma state hstate
    let originalState := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state
    let originalGamma := ATAM.System.Reseed.toOriginalState
      target alpha halphaFinite gamma
    have hbetaGammaOriginal : target.Produces beta originalGamma :=
      ATAM.System.Reseed.produces_toOriginal
        target alpha halphaFinite hbetaGamma
    have halphaGamma : target.Produces alpha originalGamma :=
      halphaBeta.trans target hbetaGammaOriginal
    rcases basis.forward halphaBeta hbetaGammaOriginal originalState hstate with
      ⟨finish, hfinishMem, hstateFinish⟩
    have hfinishTyped := basis.typed halphaGamma finish hfinishMem
    let finishState := ATAM.System.Reseed.ofOriginalState
      simulator source hsourceFinite finish
    refine ⟨finishState, ?_, ?_, ?_⟩
    · rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact hfinishTyped.1
    · exact hfinishTyped.2
    · have htransport := ATAM.System.Reseed.produces_ofOriginal
        simulator source hsourceFinite hstateFinish
      simpa [originalState, finishState] using htransport
  · intro realization hrealization hdecode
    let originalRealization := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite realization
    have hsourceRealization : simulator.Produces source originalRealization :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        simulator source hsourceFinite realization).mp hrealization
    rcases basis.cofinal halphaBeta hsourceRealization hdecode with
      ⟨core, hcoreMem, _hsourceCore, hcoreRealization⟩
    let coreState := ATAM.System.Reseed.ofOriginalState
      simulator source hsourceFinite core
    refine ⟨coreState, hcoreMem, ?_⟩
    have htransport := ATAM.System.Reseed.produces_ofOriginal
      simulator source hsourceFinite hcoreRealization
    simpa [coreState, originalRealization] using htransport

/-- Terminal represented images are preserved by hereditary reseeding.  The
reverse direction extends a canonical representative to a terminal simulator
state; target terminality then forces the decoded target continuation to be
reflexive. -/
theorem terminal_images_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (halphaFinite : alpha.1.support.Finite)
    (hsourceFinite : source.1.support.Finite) :
    representedTerminal R slice (simulator.reseed source hsourceFinite) =
      (target.reseed alpha halphaFinite).terminalAssemblies := by
  ext raw
  constructor
  · rintro ⟨state, hstateProducible, hstateTerminal, hraw⟩
    let originalState := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state
    have hsourceState : simulator.Produces source originalState :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        simulator source hsourceFinite state).mp hstateProducible
    have hstateOriginal : simulator.Producible originalState :=
      basis.source_producible.trans simulator hsourceState
    have hterminalOriginal : simulator.Terminal originalState :=
      (ATAM.System.Reseed.terminal_iff
        simulator source hsourceFinite state).mp hstateTerminal
    rcases hsimulates.equivalentProductions.terminal_sound
        hstateOriginal hterminalOriginal with
      ⟨terminalTarget, htargetProducible, htargetTerminal, htargetRaw⟩
    rcases hsimulates.follows basis.source_producible hstateOriginal
        hsourceState with
      ⟨beforeTarget, afterTarget, hbeforeRaw, hafterRaw, htargetStep⟩
    have hbeforeEq : beforeTarget = alpha := by
      apply Subtype.ext
      exact hbeforeRaw.trans basis.source_decodes
    subst beforeTarget
    have hafterEq : afterTarget = terminalTarget := by
      apply Subtype.ext
      exact hafterRaw.trans htargetRaw.symm
    subst afterTarget
    let tailTarget := ATAM.System.Reseed.ofOriginalState
      target alpha halphaFinite terminalTarget
    have htailProducible : (target.reseed alpha halphaFinite).Producible
        tailTarget := by
      rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact htargetStep
    have htailTerminal : (target.reseed alpha halphaFinite).Terminal
        tailTarget := by
      apply (ATAM.System.Reseed.terminal_iff
        target alpha halphaFinite tailTarget).mpr
      simpa [tailTarget] using htargetTerminal
    refine ⟨tailTarget, htailProducible, htailTerminal, ?_⟩
    change terminalTarget.1 = raw
    exact htargetRaw.trans hraw
  · rintro ⟨targetState, htargetProducible, htargetTerminal, hraw⟩
    let beta := ATAM.System.Reseed.toOriginalState
      target alpha halphaFinite targetState
    have halphaBeta : target.Produces alpha beta :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        target alpha halphaFinite targetState).mp htargetProducible
    have hbetaTerminal : target.Terminal beta :=
      (ATAM.System.Reseed.terminal_iff
        target alpha halphaFinite targetState).mp htargetTerminal
    have halphaRefl : target.Produces alpha alpha :=
      ATAM.System.FiniteProduces.toProduces target
        (target.dynamics.produces_refl alpha)
    rcases basis.forward halphaRefl halphaBeta source basis.root_mem with
      ⟨core, hcoreMem, _hsourceCore⟩
    have hcoreTyped := basis.typed halphaBeta core hcoreMem
    rcases simulator.exists_terminalExtension core with
      ⟨finish, hcoreFinish, hfinishTerminal⟩
    have hcoreProducible : simulator.Producible core :=
      basis.source_producible.trans simulator hcoreTyped.1
    have hfinishProducible : simulator.Producible finish :=
      hcoreProducible.trans simulator hcoreFinish
    rcases hsimulates.follows hcoreProducible hfinishProducible hcoreFinish with
      ⟨beforeTarget, afterTarget, hbeforeRaw, hafterRaw, htargetStep⟩
    have hbeforeEq : beforeTarget = beta := by
      apply Subtype.ext
      exact hbeforeRaw.trans hcoreTyped.2
    subst beforeTarget
    have hafterEq : afterTarget = beta :=
      hbetaTerminal.eq_of_produces target htargetStep
    subst afterTarget
    have hfinishDecodes : R.represented slice finish.1 = beta.1 :=
      hafterRaw.symm
    have hsourceFinish : simulator.Produces source finish :=
      hcoreTyped.1.trans simulator hcoreFinish
    let finishState := ATAM.System.Reseed.ofOriginalState
      simulator source hsourceFinite finish
    have hfinishTail : (simulator.reseed source hsourceFinite).Producible
        finishState := by
      rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact hsourceFinish
    have hfinishTerminalTail :
        (simulator.reseed source hsourceFinite).Terminal finishState := by
      apply (ATAM.System.Reseed.terminal_iff
        simulator source hsourceFinite finishState).mpr
      simpa [finishState] using hfinishTerminal
    refine ⟨finishState, hfinishTail, hfinishTerminalTail, ?_⟩
    change R.represented slice finish.1 = raw
    exact hfinishDecodes.trans hraw

/-- Reseeding at a hereditary canonical representative preserves the complete
simulation relation.  The simulator seed's finiteness is derived from clean
mapping and the finite decoded target seed; it is not an extra hypothesis. -/
theorem Simulates.reseed_of_canonicalTail
    (hsimulates : Simulates R slice simulator target)
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (halphaFinite : alpha.1.support.Finite) :
    Simulates R slice
      (simulator.reseed source
        (basis.source_finite hsimulates halphaFinite))
      (target.reseed alpha halphaFinite) := by
  let hsourceFinite := basis.source_finite hsimulates halphaFinite
  change Simulates R slice
    (simulator.reseed source hsourceFinite)
    (target.reseed alpha halphaFinite)
  refine {
    equivalentProductions := {
      producible_images := basis.producible_images_reseed hsimulates
        halphaFinite hsourceFinite
      terminal_images := basis.terminal_images_reseed hsimulates
        halphaFinite hsourceFinite
      clean := ?_ }
    follows := basis.follows_reseed hsimulates halphaFinite hsourceFinite
    models := basis.models_reseed halphaFinite hsourceFinite }
  intro state hstate
  exact basis.clean_reseed hsimulates hsourceFinite state hstate

end CanonicalTailBasis

end Simulation

end Tile



end

-- source: Tile.Simulation.FiniteSeedLift
section

namespace Tile

namespace Simulation

open ATAM

universe u v

/-- Canonical singleton-seed universality implies ordinary universality for
every finite stable temperature-one target seed.

For a target `T`, choose one occupied seed tile and grow the complete seed in
the singleton-rooted presentation `T₀`.  The canonical producer at that
reached target state supplies a simulator source whose selected tail
representatives are future-complete.  Reseeding both systems there preserves
full simulation, while reseeding `T₀` at the grown state recovers `T` exactly.

This is a pointwise semantic theorem.  An executable compiler must additionally
compute and serialize the chosen simulator source; a post-hoc existential
choice of that finite seed does not establish the paper's computability claim.

The theorem is dimension-generic.  Its intended application takes a fixed
three-dimensional temperature-one platform, the planar embedding, and
two-dimensional targets. -/
theorem CanonicalPointwiseUniversalAt.finiteSeed_of_singleton
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    (huniversal : CanonicalPointwiseUniversalAt.{u, v} platform 1 slice
      SingletonSeedTemperatureOneATAM.{u}) :
    PointwiseUniversalAt platform 1 slice
      FiniteSeedTemperatureOneATAM.{u} := by
  intro target htarget
  let T := target.system
  have htemperature : T.TemperatureOne := htarget.1
  rcases ATAM.System.SingletonRoot.exists_singleton_rooting T htemperature with
    ⟨root, rootTile, hroot, _hglue, _htileSet, _htemperature,
      hsingleton, _hseedRaw, hseedRun⟩
  let T₀ : System targetDim target.Label :=
    ATAM.System.SingletonRoot.system T htemperature hroot
  let alpha : T₀.State :=
    ATAM.System.SingletonRoot.originalSeedState T htemperature hroot
  let rootedTarget : PackedSystem.{u} targetDim := {
    Label := target.Label
    labelDecidableEq := target.labelDecidableEq
    system := T₀ }
  have hrootedClass : SingletonSeedTemperatureOneATAM rootedTarget := by
    constructor
    · exact ATAM.System.SingletonRoot.system_temperatureOne
        T htemperature hroot
    · exact ⟨root, hsingleton⟩
  rcases huniversal rootedTarget hrootedClass with ⟨certified⟩
  have halphaProducible : T₀.Producible alpha :=
    ATAM.System.FiniteProduces.toProduces T₀ hseedRun
  rcases certified.canonicalTail alpha halphaProducible with
    ⟨⟨source, basis⟩⟩
  have halphaFinite : alpha.1.support.Finite := by
    simpa [alpha] using T.seed_finite
  let hsourceFinite : source.1.support.Finite :=
    basis.source_finite certified.pointwise.simulates halphaFinite
  have htargetSystem : T₀.reseed alpha halphaFinite = T := by
    exact ATAM.System.SingletonRoot.reseed_originalSeed_eq
      T htemperature hroot halphaFinite
  have hsimulates :
      Simulates certified.pointwise.representation slice
        (certified.pointwise.simulator.reseed source hsourceFinite)
        (T₀.reseed alpha halphaFinite) :=
    CanonicalTailBasis.Simulates.reseed_of_canonicalTail
      certified.pointwise.simulates basis halphaFinite
  refine ⟨{
    scale := certified.pointwise.scale
    simulator := certified.pointwise.simulator.reseed source hsourceFinite
    programmed := certified.pointwise.programmed.reseed source hsourceFinite
    representation := certified.pointwise.representation
    simulates := ?_ }⟩
  rw [htargetSystem] at hsimulates
  exact hsimulates

end Simulation

end Tile



end

-- source: Tile.Construction.Native.CommitDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Native.CommitDecoder

namespace CommitLayout

variable {Cell Tile Side Target : Type*} (L : CommitLayout Cell Tile Side Target)

/-- **Range over arbitrary content.**  If every seed name and every entry reading lies in
`inventory`, every defined decode does; no reachability of the content is used. -/
theorem decode_mem {inventory : Set Target}
    (hseed : ∀ τ t, L.seedOf τ = some t → t ∈ inventory)
    (hentry : ∀ d k c t, L.entry d k c = some t → t ∈ inventory)
    {c : Configuration Cell Tile} {t : Target} (h : L.decode c = some t) : t ∈ inventory := by
  obtain ⟨τ, _, hbranch⟩ := (L.decode_eq_some_iff c t).mp h
  rcases hbranch with hs | ⟨_, d, k, _, _, he⟩
  · exact hseed τ t hs
  · exact hentry d k c t he

variable {simDim targetDim : ℕ} {scale : ℕ+}

/-- **`RangeIn` for arbitrary block content**, from the range of the seed table and of
the entry reader. -/
theorem toRepresentation_rangeIn
    (L : CommitLayout (Blocks.Offset simDim scale) Tile Side Target)
    (inventory : Finset Target)
    (hseed : ∀ τ t, L.seedOf τ = some t → t ∈ inventory)
    (hentry : ∀ d k c t, L.entry d k c = some t → t ∈ inventory) :
    (L.toRepresentation (targetDim := targetDim)).RangeIn inventory :=
  fun _ _ h => L.decode_mem (inventory := (inventory : Set Target)) hseed hentry h

end CommitLayout

end Tile.Construction.Native.CommitDecoder



end

-- source: Tile.Simulation.CanonicalCoverage
section

namespace Tile

namespace Simulation

open ATAM

open Tile.ATAM.RelabelContract

universe u v

section Ambient

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}
  [DecidableEq LabelA] [DecidableEq LabelB]

end Ambient

section Lists

variable {α : Type u} [DecidableEq α]

end Lists

namespace CanonicalTargetCode

variable {d : ℕ} {LabelA : Type u} [DecidableEq LabelA] (S : System d LabelA)

theorem ofSystem_seed_length : (ofSystem S).seed.length = (seedCells S).length := by
  simp [ofSystem]

/-- A singleton-support seed serializes to exactly one entry. -/
theorem ofSystem_seed_length_singleton {p : Geometry.Position d}
    (h : S.seed.support = {p}) : (ofSystem S).seed.length = 1 := by
  rw [ofSystem_seed_length, seedCells, Finset.length_toList]
  have : S.seed_finite.toFinset = {p} := by
    ext q
    rw [Set.Finite.mem_toFinset, h, Set.mem_singleton_iff, Finset.mem_singleton]
  rw [this, Finset.card_singleton]

end CanonicalTargetCode

/-- **Coverage of the endgame class.**  Every singleton-seed temperature-one
target is a relabeling of the decoded system of a valid canonical code with
temperature `1` and exactly one seed entry. -/
theorem coversUpTo_singletonSeed {d : ℕ} :
    CoversUpTo (fun code : CanonicalTargetCode d => code.temperature = 1 ∧ code.seed.length = 1)
      (SingletonSeedTemperatureOneATAM.{u} (d := d)) := by
  rintro target ⟨htemp, p, hsupp⟩
  exact ⟨CanonicalTargetCode.ofSystem target.system, CanonicalTargetCode.ofSystem_valid _,
    ⟨htemp, CanonicalTargetCode.ofSystem_seed_length_singleton _ hsupp⟩,
    ⟨CanonicalTargetCode.relabelingOfSystem target.system⟩⟩

end Simulation

end Tile



end

-- source: Tile.Simulation.CanonicalRelabelTarget
section

namespace Tile

namespace Simulation

open ATAM

universe u u₁ u₂ v w₁ w₂

section Basis

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabelA : Type w₁} {TargetLabelB : Type w₂}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabelA]
  [DecidableEq TargetLabelB]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabelA))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {targetA : System targetDim TargetLabelA}
  {targetB : System targetDim TargetLabelB}

end Basis

section Package

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel} {temperature : ℕ}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}

/-- **Canonical coverage.**  If every admissible valid canonical code has a
canonical pointwise simulation of its decoded target whose representation
ranges in that target's inventory, then every target covered up to
relabeling has one, with the same platform, temperature, and slice. -/
theorem CanonicalPointwiseUniversalAt.of_coversUpTo
    {admissible : CanonicalTargetCode targetDim → Prop}
    {targetClass : PackedSystem.{u} targetDim → Prop}
    (hcovers : CoversUpTo admissible targetClass)
    (hcanonical : ∀ (code : CanonicalTargetCode targetDim) (hcode : code.Valid),
      admissible code →
        ∃ cp : CanonicalPointwiseSimulation platform temperature slice (code.packed hcode),
          cp.pointwise.representation.RangeIn (code.system hcode).tileSet) :
    CanonicalPointwiseUniversalAt platform temperature slice targetClass := by
  intro target htarget
  obtain ⟨code, hcode, hadmissible, ⟨rho⟩⟩ := hcovers target htarget
  obtain ⟨cp, hrange⟩ := hcanonical code hcode hadmissible
  exact ⟨cp.relabelTarget rho hrange⟩

end Package

end Simulation

end Tile



end

-- source: Tile.Simulation.CanonicalEndgame
section

namespace Tile

namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  (platform : TilePlatform simulatorDim SimulatorLabel)
  (slice : Blocks.SliceEmbedding targetDim simulatorDim)

/-- Canonical-code certificates give canonical singleton-seed universality. -/
theorem canonicalPointwiseUniversalAt_singletonSeed_of_certified
    (hcert : CanonicalCodeCertified platform slice) :
    CanonicalPointwiseUniversalAt.{u, v} platform 1 slice
      SingletonSeedTemperatureOneATAM.{u} :=
  CanonicalPointwiseUniversalAt.of_coversUpTo coversUpTo_singletonSeed
    fun code hcode hadmissible => hcert code hcode hadmissible

/-- **The semantic positive theorem, reduced.**  Canonical-code certificates
on a fixed platform give pointwise universality for every finite stable
temperature-one target seed. -/
theorem pointwiseUniversalAt_finiteSeed_of_certified
    (hcert : CanonicalCodeCertified platform slice) :
    PointwiseUniversalAt platform 1 slice FiniteSeedTemperatureOneATAM.{u} :=
  CanonicalPointwiseUniversalAt.finiteSeed_of_singleton
    (canonicalPointwiseUniversalAt_singletonSeed_of_certified platform slice hcert)

end Simulation

end Tile



end

-- source: Tile.Construction.Select.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Select.Sites

open Tile.Geometry Tile.ATAM Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Race.Generated (pos)

variable {T : Type*} {code : CanonicalTargetCode 2}

theorem cand_mem (hcode : code.Valid) (n : ℕ) (d : Fin 4) (k : ℕ)
    {t : TileType 2 (GluePort code.Label)} (h : cand code n d k = some t) :
    t ∈ (code.system hcode).tileSet := by
  unfold cand at h
  split_ifs at h
  obtain ⟨tc, htc, rfl⟩ := Option.map_eq_some_iff.mp h
  show code.decodeTile tc ∈ code.tileFinset
  unfold CanonicalTargetCode.tileFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨tc, List.mem_of_getElem? htc, rfl⟩)

end Tile.Construction.Select.Sites

namespace Tile.Construction.Select.Sites

end Tile.Construction.Select.Sites



end

-- source: Tile.Construction.Model.Witness
section

set_option autoImplicit false

namespace Tile.Construction.Model.Witness

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

universe u

variable {L : Type} [DecidableEq L]

namespace R5CodeData

variable {platform : TilePlatform 3 L} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- **A1 `rangeIn`**, over arbitrary block contents, from the seed-naming input
and the range of the positional entry table. -/
theorem rangeIn (D : R5CodeData platform index code hcode) :
    D.representation.RangeIn (code.system hcode).tileSet :=
  CommitLayout.toRepresentation_rangeIn D.layout _ D.seed_names
    (fun d k _ _ h => Tile.Construction.Select.Sites.cand_mem hcode D.n d k h)

end R5CodeData

section Demand

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+} {U : System 3 SL}

variable (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
  (slice : Blocks.SliceEmbedding 2 3)
  (M : R5Service.Model U (TileType 2 (GluePort TL))) (T : System 2 TL)

end Demand

section FiniteStep

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {TargetLabel : Type*}

end FiniteStep

namespace R5Residuals

variable {platform : TilePlatform 3 L} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode 2} {hcode : code.Valid}

end R5Residuals

end Tile.Construction.Model.Witness

namespace Tile.Construction.Model.Witness

end Tile.Construction.Model.Witness



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem rangeIn : (representation code hcode hseed scalePred decoder).RangeIn
    (code.system hcode).tileSet :=
  (codeData code hcode hseed scalePred decoder).rangeIn

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Platform.Semantics
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Semantics

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace CertifiedSteps

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable (C : (simulator code hcode hseed).State → (code.system hcode).State → Type)

variable (Emb : ∀ {G H : (simulator code hcode hseed).State}
  {alpha beta : (code.system hcode).State}, C G alpha → C H beta → Type)

end CertifiedSteps

/-- The canonical endgame preserves arbitrary finite stable target seeds and
all target-label universes; this conclusion has the unchanged I2 strength. -/
theorem pointwise_of_certified
    (h : CanonicalCodeCertified Tile.Construction.Platform.Platform.platform
        Tile.Construction.Encoding.GridLayout.slice) :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} :=
  pointwiseUniversalAt_finiteSeed_of_certified _ _ h

end

end Tile.Construction.Platform.Semantics



end

-- source: Tile.Construction.Platform.PointwiseUniversalReduction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.PointwiseUniversalReduction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Platform.Semantics

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The unchanged I2 scope on S*: temperature one and arbitrary finite
stable target seeds, at every target-label universe. Generic CFF/HSE and
fixed-envelope omega adapters consume the exact same lineage family. -/
theorem i2_of_open_proof (h : I2Open) :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} := by
  have residue : Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption :=
    Tile.Construction.Passes.Cbp.InstalledContracts.residueAbsorption
  have headers : Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures :=
    Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures
  apply Tile.Construction.Platform.Semantics.pointwise_of_certified
  obtain ⟨certificate,valid⟩ := h.orientation
  intro code hcode admissible
  obtain ⟨h1,hseed⟩ := admissible
  have authenticated := joint_sender_material certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
  have cleanRoots := Tile.Construction.Invariant.CleanRoot.finite_clean_and_root_ownership
      certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed authenticated
  have commit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
          (code.system hcode) := by
    intro before after event beforeProduced x tile wasNone isSome alpha alphaProduced image_eq
    have step : (simulator code hcode hseed).OneStep before after := by
      refine ⟨event.position,event.tile,event.canAttach.1,event.canAttach.2.1,?_⟩
      exact RepresentationCommitSound.event_after_val (simulator code hcode hseed) event
    have afterProduced : (simulator code hcode hseed).Producible after :=
      beforeProduced.trans _ (System.FiniteProduces.toProduces _
          (Relation.ReflTransGen.single step))
    obtain ⟨history⟩ := SourceHistory.nonempty_of_producible afterProduced
    obtain ⟨raw,ancestry,⟨materials⟩⟩ := authenticated after history
    exact Tile.Construction.Transport.ReceiverGeometry.first_decode_legality certificate valid
      Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
          Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
          Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
      residue Tile.Construction.Passes.Lift.LftCodebook.codebook
          Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
      event beforeProduced history raw ancestry materials x tile wasNone isSome
      alpha alphaProduced image_eq
  have clean : ∀ source : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState source →
      (representation code hcode hseed).MapsCleanly Tile.Construction.Encoding.GridLayout.slice
          source.1 := by
    intro source produced
    obtain ⟨history⟩ := SourceHistory.nonempty_of_producible
      (System.FiniteProduces.toProduces _ produced)
    obtain ⟨raw,ancestry,⟨materials⟩⟩ := authenticated source history
    exact (cleanRoots source history raw ancestry materials).2 produced
  have extension : RelativeExtension code hcode hseed := relative_extension certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  have hse : CertifiedSteps.HSE (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) :=
          Tile.Construction.Tower.HseExtraction.hereditary_safe_extraction certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    extension cleanRoots commit
  have step : CertifiedSteps.Step (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := colored_one_step certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed extension hse
  have tower : CertifiedSteps.Tower (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := Tile.Construction.Tower.Sites.coherent_tower cleanRoots
  let family := Tile.Construction.Platform.Semantics.canonical_of_certified_steps
    (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed)
    (seedLineage code hcode hseed) (fun certificate => certificate.typed) step hse tower
  have moves := finite_envelope_move certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  refine ⟨Tile.Construction.Platform.Semantics.canonical_of_semantics code hcode hseed commit clean
    family.1 family.2 moves,?_⟩
  change (representation code hcode hseed).RangeIn (code.system hcode).tileSet
  exact Tile.Construction.Platform.Construction.rangeIn code hcode hseed 0 []

end

end Tile.Construction.Platform.PointwiseUniversalReduction



end

section
universe u
open Tile in
open Tile.Construction in
open Tile.Construction.Platform in
open Tile.Construction.Platform.PointwiseUniversalReduction in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
theorem solution :
    ∀ (h : I2Open),
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} :=
  @Tile.Construction.Platform.PointwiseUniversalReduction.i2_of_open_proof
end
