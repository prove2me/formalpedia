-- Prove2me | solution 1 for Tile.Construction.Native.ExecutableCompiler.compile_correct
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T12:52:34.130247+00:00
-- url     : https://prove2.me/submissions/af03b46f-b95a-442a-9dda-5b6b68b0c514

import Definitions.hex_7d.hex_3f.Def_Tile_Simulation_CanonicalSeedSerialization
import Definitions.hex_d4.hex_ce.Def_Tile_Simulation_ProgramNormalization
import Definitions.hex_35.hex_04.Def_Tile_ATAM_SingletonRoot_part2
import Definitions.hex_d6.hex_38.Def_Tile_Construction_Platform_CanonicalCertificate
import Definitions.hex_5d.hex_36.Def_Tile_Simulation_FiniteSeedGrow
import Definitions.hex_be.hex_92.Def_Tile_Simulation_CanonicalMinimalSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Simulation.BoundedLengthSearch
section

namespace Tile

namespace Simulation

namespace BoundedLengthSearch

theorem firstBelow_spec (P : ℕ → Bool) (m : ℕ) :
    (firstBelow P m = none ↔ ∀ j < m, P j = false) ∧
      ∀ k, firstBelow P m = some k ↔
        k < m ∧ P k = true ∧ ∀ j < k, P j = false := by
  induction m with
  | zero =>
      have h0 : firstBelow P 0 = none := rfl
      rw [h0]
      exact ⟨⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => rfl⟩,
        fun k => ⟨fun h => absurd h (by simp), fun h => absurd h.1 (Nat.not_lt_zero k)⟩⟩
  | succ m ih =>
      obtain ⟨ihn, ihs⟩ := ih
      rcases hcase : firstBelow P m with _ | j
      · have hall := ihn.1 hcase
        have hstep : firstBelow P (m + 1) = bif P m then some m else none := by
          show Option.casesOn (motive := fun _ => Option ℕ) (firstBelow P m) _ some = _
          rw [hcase]
        rw [hstep]
        cases hp : P m
        · refine ⟨⟨fun _ j hj => ?_, fun _ => rfl⟩,
            fun k => ⟨fun h => absurd h (by simp), ?_⟩⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact hall j hj
            · exact hp
          · rintro ⟨hk, hpk, _⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
            · rw [hall k hk] at hpk; exact absurd hpk (by simp)
            · rw [hp] at hpk; exact absurd hpk (by simp)
        · refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩, fun k => ⟨?_, ?_⟩⟩
          · have := h m (Nat.lt_succ_self m)
            rw [hp] at this; exact absurd this (by simp)
          · intro h
            have hk : m = k := Option.some.inj h
            subst hk
            exact ⟨Nat.lt_succ_self _, hp, hall⟩
          · rintro ⟨hk, hpk, _⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
            · rw [hall k hk] at hpk; exact absurd hpk (by simp)
            · rfl
      · obtain ⟨hjm, hpj, hbj⟩ := (ihs j).1 hcase
        have hstep : firstBelow P (m + 1) = some j := by
          show Option.casesOn (motive := fun _ => Option ℕ) (firstBelow P m) _ some = _
          rw [hcase]
        rw [hstep]
        refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩, fun k => ⟨?_, ?_⟩⟩
        · have := h j (by omega)
          rw [hpj] at this; exact absurd this (by simp)
        · intro h
          have hk : j = k := Option.some.inj h
          subst hk
          exact ⟨by omega, hpj, hbj⟩
        · rintro ⟨hk, hpk, hbk⟩
          rcases lt_trichotomy j k with h | h | h
          · rw [hbk j h] at hpj; exact absurd hpj (by simp)
          · rw [h]
          · rw [hbj k h] at hpk; exact absurd hpk (by simp)

/-- A witness below `m` makes the search succeed. -/
theorem firstBelow_isSome {P : ℕ → Bool} {m k : ℕ} (hk : k < m) (hP : P k = true) :
    ∃ j, firstBelow P m = some j ∧ j ≤ k := by
  cases h : firstBelow P m with
  | none =>
      have := ((firstBelow_spec P m).1.1 h) k hk
      rw [hP] at this; exact absurd this (by simp)
  | some j =>
      obtain ⟨_, hj, hbelow⟩ := ((firstBelow_spec P m).2 j).1 h
      refine ⟨j, rfl, ?_⟩
      by_contra hlt
      have := hbelow k (by omega)
      rw [hP] at this; exact absurd this (by simp)

theorem anyBelow_iff (P : ℕ → Bool) (m : ℕ) :
    anyBelow P m = true ↔ ∃ k < m, P k = true := by
  unfold anyBelow
  constructor
  · intro h
    cases hf : firstBelow P m with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some k =>
        obtain ⟨hk, hp, _⟩ := ((firstBelow_spec P m).2 k).1 hf
        exact ⟨k, hk, hp⟩
  · rintro ⟨k, hk, hp⟩
    obtain ⟨j, hj, _⟩ := firstBelow_isSome hk hp
    rw [hj]; rfl

/-- Exhaustive enumeration: every sequence of length `len` over `Fin A` is read
off its own index below `A ^ len`. -/
theorem seqAt_finFunctionFinEquiv {A len : ℕ} (f : Fin len → Fin A) (j : Fin len) :
    seqAt A (finFunctionFinEquiv f) j = f j := by
  unfold seqAt
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f) j
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- **Specification of the least-length search.**  If some admissible pair
exists with length at most `Lmax`, the search returns an admissible pair whose
length is at most the length of every admissible pair. -/
theorem leastLength_spec (A Lmax : ℕ) (valid : ℕ → ℕ → Bool)
    {len₀ idx₀ : ℕ} (hlen₀ : len₀ ≤ Lmax) (hidx₀ : idx₀ < A ^ len₀)
    (hvalid₀ : valid len₀ idx₀ = true) :
    ∃ len idx, leastLength A Lmax valid = some (len, idx) ∧
      idx < A ^ len ∧ valid len idx = true ∧
      ∀ len' idx', len' ≤ Lmax → idx' < A ^ len' → valid len' idx' = true →
        len ≤ len' := by
  have hany : (fun len => anyBelow (valid len) (A ^ len)) len₀ = true :=
    (anyBelow_iff _ _).2 ⟨idx₀, hidx₀, hvalid₀⟩
  obtain ⟨len, hlen, _⟩ := firstBelow_isSome
    (P := fun len => anyBelow (valid len) (A ^ len)) (by omega : len₀ < Lmax + 1) hany
  obtain ⟨_, hlenAny, hbelow⟩ := ((firstBelow_spec _ _).2 len).1 hlen
  obtain ⟨idx, hidx, hvalid⟩ := (anyBelow_iff _ _).1 hlenAny
  obtain ⟨idx', hidx', _⟩ := firstBelow_isSome hidx hvalid
  obtain ⟨hlt', hvalid', _⟩ := ((firstBelow_spec _ _).2 idx').1 hidx'
  refine ⟨len, idx', ?_, hlt', hvalid', ?_⟩
  · unfold leastLength
    rw [hlen]
    show Option.map _ (firstBelow (valid len) (A ^ len)) = _
    rw [hidx']
    rfl
  · intro len' idx' hle hlt hv
    by_contra hcon
    have := hbelow len' (by omega)
    rw [(anyBelow_iff _ _).2 ⟨idx', hlt, hv⟩] at this
    exact absurd this (by simp)

end BoundedLengthSearch

end Simulation

end Tile



end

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

-- source: Tile.Checker.FiniteSeedCertificate
section

namespace Tile

namespace Checker

namespace FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Manifest

omit [DecidableEq Label] in
/-- A member of a coordinate-injective manifest is materialized at its named
position with its exact tile value. -/
theorem raw_apply_of_mem_of_position_nodup
    {manifest : Manifest d Label} {cell : SeedCell d Label}
    (hcell : cell ∈ manifest)
    (hnodup : (manifest.map SeedCell.position).Nodup) :
    manifest.raw cell.position = some cell.tile := by
  induction manifest with
  | nil => simp at hcell
  | cons head tail ih =>
      simp only [List.mem_cons] at hcell
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rw [raw]
      rcases hcell with rfl | htail
      · exact Configuration.place_same _ _ _
      · have hne : cell.position ≠ head.position := by
          intro equality
          apply hnodup.1
          rw [← equality]
          exact List.mem_map_of_mem htail
        rw [Configuration.place_of_ne _ _ hne]
        exact ih htail hnodup.2

end Manifest

end FiniteSeed

end Checker

end Tile



end

-- source: Tile.Construction.Seed.Columns
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

theorem pos_eq_iff {a b c a' b' c' : ℤ} :
    pos a b c = pos a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0, by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem cellPos_eq_iff {o : Position 3} {i j : ℕ} {e e' : Entry} :
    cellPos o i e = cellPos o j e' ↔
      32 * (i : ℤ) + e.x = 32 * (j : ℤ) + e'.x ∧ e.y = e'.y ∧ e.z = e'.z := by
  unfold cellPos
  rw [add_right_inj, pos_eq_iff]

theorem mem_seedManifest {T : Templates} {o : Position 3} {w : List Bool}
    {c : SeedCell 3 Label} :
    c ∈ seedManifest T o w ↔ ∃ i < w.length, ∃ e ∈ colTemplate T w i, c = colCell o i e := by
  simp only [seedManifest, column, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩

theorem allBool_iff (p : Bool → Bool) : allBool p = true ↔ ∀ b, p b = true := by
  constructor
  · intro h b
    simp only [allBool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases b
    · exact h.1
    · exact h.2
  · intro h
    simp [allBool, h]

section Checks

variable {T : Templates} (hT : checksB T = true)

include hT

theorem checks_template (b f l : Bool) : templateB T b f l = true := by
  have h := (Bool.and_eq_true_iff.mp hT).1
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h b) f) l

theorem checks_adj (b f b' l' : Bool) : adjB (T b f false) (T b' false l') = true := by
  have h := (Bool.and_eq_true_iff.mp hT).2
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp
    ((allBool_iff _).mp h b) f) b') l'

theorem checks_nodup (b f l : Bool) : nodupB (T b f l) = true := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem checks_hi (b f l : Bool) : ∀ e ∈ T b f l, e.x ≤ 32 := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem checks_lo (b l : Bool) : ∀ e ∈ T b false l, -1 ≤ e.x := by
  have h := checks_template hT b false l
  simp only [templateB, Bool.and_eq_true, Bool.false_or, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.2

end Checks

theorem linkB_iff {e e' : Entry} {k : ℕ} {s : ℤ} :
    linkB e e' k s = true ↔
      k < 6 ∧ e'.x = e.x + dx k + s ∧ e'.y = e.y + dy k ∧ e'.z = e.z + dz k ∧
        e.code k ≠ 0 ∧ e.code k = e'.code (opp k) := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
  tauto

theorem sameCoord_false {e e' : Entry} (h : (!sameCoord e e') = true) :
    ¬(e.x = e'.x ∧ e.y = e'.y ∧ e.z = e'.z) := by
  rintro ⟨hx, hy, hz⟩
  simp [sameCoord, hx, hy, hz] at h

theorem nodupB_map (o : Position 3) (i : ℕ) :
    ∀ l : List Entry, nodupB l = true → (l.map (cellPos o i)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, h => by
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true] at h
      refine List.nodup_cons.mpr ⟨?_, nodupB_map o i rest h.2⟩
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
      exact sameCoord_false (h.1 e' he') ⟨by omega, hy.symm, hz.symm⟩

section Separation

variable {T : Templates} (hT : checksB T = true) (o : Position 3)

include hT

theorem colTemplate_hi (w : List Bool) (i : ℕ) : ∀ e ∈ colTemplate T w i, e.x ≤ 32 :=
  checks_hi hT _ _ _

theorem colTemplate_lo (w : List Bool) {i : ℕ} (hi : i ≠ 0) :
    ∀ e ∈ colTemplate T w i, -1 ≤ e.x := by
  have h0 : (i == 0) = false := by simpa using hi
  unfold colTemplate
  rw [h0]
  exact checks_lo hT _ _

/-- Columns `i < j` share no cell. -/
theorem columns_disjoint (w : List Bool) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    {e e' : Entry} (he : e ∈ colTemplate T w i) (he' : e' ∈ colTemplate T w j) :
    cellPos o i e ≠ cellPos o j e' := by
  intro heq
  obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
  have hhi := colTemplate_hi hT w i e he
  have hlo := colTemplate_lo hT w (by omega : j ≠ 0) e' he'
  have hj1 : j = i + 1 := by omega
  subst hj1
  have hlast : (i + 1 == w.length) = false := by simpa using (by omega : i + 1 ≠ w.length)
  have hfirst : (i + 1 == 0) = false := by simp
  unfold colTemplate at he he'
  rw [hlast] at he
  rw [hfirst] at he'
  have hadj := checks_adj hT (w.getD i false) (i == 0) (w.getD (i + 1) false)
    (i + 1 + 1 == w.length)
  simp only [adjB, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at hadj
  have hx' : e.x = e'.x + 32 := by push_cast at hx; omega
  have := hadj e ⟨he, by omega⟩ e' ⟨he', by omega⟩
  simp [hx', hy, hz] at this

/-- **Distinct positions.** For every word the manifest names every position
at most once. -/
theorem seedManifest_position_nodup (w : List Bool) :
    ((seedManifest T o w).map SeedCell.position).Nodup := by
  have hmap : (seedManifest T o w).map SeedCell.position =
      (List.range w.length).flatMap fun i => (colTemplate T w i).map (cellPos o i) := by
    simp only [seedManifest, column, List.map_flatMap, List.map_map]
    rfl
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold colTemplate
    exact nodupB_map o i _ (checks_nodup hT _ _ _)
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := w.length))
    intro i j hi hj hij
    simp only [Function.onFun]
    intro p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hp'
    exact columns_disjoint hT o w hij (List.mem_range.mp hj) he he' heq.symm

end Separation

section Reach

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

end Reach

section Exposed

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

variable {code : ℕ} (hE : exposedB T code = true)

include hE

end Exposed

end Tile.Construction.Seed.Columns



end

-- source: Tile.ATAM.FiniteRun
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PlacementRun

/-- A genuine run's final support is exactly its initial support plus its placements. -/
theorem support_eq (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish) :
    finish.1.support = start.1.support ∪ placedSupport placements := by
  induction run with
  | nil =>
      ext position
      simp [placedSupport]
  | @cons before finish placement rest enabled tail ih =>
      rw [ih, S.attachState_val, Configuration.support_place]
      ext position
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq,
        placedSupport, List.mem_cons]
      constructor
      · rintro ((rfl | hstart) | ⟨later, hlater, hlaterPosition⟩)
        · exact Or.inr ⟨placement, Or.inl rfl, rfl⟩
        · exact Or.inl hstart
        · exact Or.inr ⟨later, Or.inr hlater, hlaterPosition⟩
      · rintro (hstart | ⟨later, rfl | hlater, hlaterPosition⟩)
        · exact Or.inl (Or.inr hstart)
        · exact Or.inl (Or.inl hlaterPosition.symm)
        · exact Or.inr ⟨later, hlater, hlaterPosition⟩

end PlacementRun

end System

end ATAM

end Tile



end

-- source: Tile.Construction.Seed.ColumnsFast
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

theorem distinctBits_sound : ∀ (ks : List ℕ) (m : ℕ), distinctBits ks m = true →
    (∀ x ∈ ks, m.testBit x = false) ∧ ks.Nodup := by
  intro ks
  induction ks with
  | nil => intro m _; simp
  | cons k ks ih =>
      intro m h
      simp only [distinctBits, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hk, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih _ hrest
      have hx : ∀ x ∈ ks, m.testBit x = false ∧ x ≠ k := by
        intro x hx
        have := h1 x hx
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
        exact ⟨this.1, fun hxk => by simp [hxk] at this⟩
      refine ⟨?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hk
        · exact (hx x hx').1
      · exact List.nodup_cons.mpr ⟨fun hmem => (hx k hmem).2 rfl, h2⟩

/-- Two entries with the same coordinates have the same key. -/
theorem entryKey_eq_of_sameCoord {e e' : Entry} (h : sameCoord e e' = true) :
    entryKey e = entryKey e' := by
  simp only [sameCoord, Bool.and_eq_true, beq_iff_eq] at h
  simp only [entryKey, wKey, h.1.1, h.1.2, h.2]

/-- Distinct keys give distinct coordinates. -/
theorem nodupB_of_keys : ∀ (l : List Entry), (l.map entryKey).Nodup → nodupB l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
      intro h
      obtain ⟨hk, hl⟩ := List.nodup_cons.mp h
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      refine ⟨fun e' he' => ?_, ih hl⟩
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact hk (List.mem_map.mpr ⟨e', he', (entryKey_eq_of_sameCoord hc).symm⟩)

theorem nodupB_of_fast {l : List Entry} (h : nodupFast l = true) : nodupB l = true :=
  nodupB_of_keys l (distinctBits_sound _ _ h).2

theorem bridgeB_of_at {tm : List Entry} {w : ℕ × ℕ × ℕ} (h : bridgeAt tm w = true) :
    bridgeB tm = true := by
  unfold bridgeAt at h
  split at h
  · rename_i eB eA hB hA
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hmB := List.mem_of_getElem? hB
    have hmA := List.mem_of_getElem? hA
    simp only [bridgeB, List.any_eq_true, Bool.and_eq_true]
    refine ⟨eB, hmB, h1, eA, hmA, by simp [h2], ?_⟩
    exact ⟨w.2.2, List.mem_range.mpr h3, h4⟩
  · exact absurd h (by simp)

theorem templateB_of_fast {T : Templates} {W : BridgeWit} {b f l : Bool}
    (h : templateFast T W b f l = true) : templateB T b f l = true := by
  simp only [templateFast, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hw⟩, hx⟩, hf⟩, hb⟩, he⟩ := h
  simp only [templateB, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨nodupB_of_fast hn, hw⟩, hx⟩, hf⟩, ?_⟩, he⟩
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr (bridgeB_of_at hb)

theorem checksB_of_fast {T : Templates} {W : BridgeWit} (h : checksFast T W = true) :
    checksB T = true := by
  simp only [checksFast, Bool.and_eq_true] at h
  unfold checksB
  rw [Bool.and_eq_true]
  refine ⟨(allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr fun l =>
    templateB_of_fast ((allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h.1 b) f) l), h.2⟩

end Tile.Construction.Seed.Columns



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

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

/-- All finite obligations of the eight templates, decided by the kernel (linear-pass form, `Tile.Construction.Seed.ColumnsFast`). -/
theorem templates_checks : checksB templates = true :=
  checksB_of_fast (W := bridgeWit) (by decide +kernel)

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Seed.MacroSeedBranch
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.Columns

section MapChecks

variable (F : Entry → Entry)

variable {F}

theorem nodupB_map (hK : KeepsShape F) : ∀ l : List Entry, nodupB (l.map F) = nodupB l
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, nodupB, List.all_map, Function.comp_def, sameCoord, hK.x, hK.y,
      hK.z, nodupB_map hK rest]

theorem adjB_map (hK : KeepsShape F) (l l' : List Entry) :
    adjB (l.map F) (l'.map F) = adjB l l' := by
  simp only [adjB, List.filter_map, List.all_map, Function.comp_def, hK.x, hK.y, hK.z]

theorem rootZ_map (hK : KeepsShape F) (T : Templates) :
    rootZ (fun b f l => (T b f l).map F) = rootZ T := by
  unfold rootZ
  dsimp only
  rw [List.find?_map]
  have hp : ((fun e : Entry => !e.route && e.pd == 6) ∘ F) = fun e => !e.route && e.pd == 6 := by
    funext e
    simp only [Function.comp_apply, hK.route, hK.pd]
  rw [hp]
  cases List.find? (fun e : Entry => !e.route && e.pd == 6) (T false true false) with
  | none => rfl
  | some e => exact hK.z e

theorem anchorB_map (hK : KeepsShape F) (T : Templates) (e : Entry) :
    anchorB (fun b f l => (T b f l).map F) (F e) = anchorB T e := by
  unfold anchorB
  rw [rootZ_map hK T, hK.route, hK.x, hK.y, hK.z]

variable {T : Templates} {P : Entry → Prop}
  (hP : ∀ b f l, ∀ e ∈ T b f l, P e)
  (hL : ∀ e e', P e → P e' → ∀ (k : ℕ) (s : ℤ), (s = 0 ∨ s = 32) → (e.route = true ∨ k = e.pd) →
    linkB e e' k s = true → linkB (F e) (F e') k s = true)

include hP hL

theorem parentB_map (hK : KeepsShape F) (first : Bool) (pre : List Entry) (e : Entry)
    (hpre : ∀ e' ∈ pre, P e') (he : P e) (h : parentB T first pre e = true) :
    parentB (fun b f l => (T b f l).map F) first (pre.map F) (F e) = true := by
  unfold parentB at h ⊢
  rw [hK.pd, hK.prev]
  split_ifs at h ⊢
  · simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    simp only [prevOK, allBool, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h2 ⊢
    intro b hb f hf
    obtain ⟨e', he', hr, hl⟩ := h2 b hb f hf
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · rw [hK.pd]
      exact hL e e' he (hP b f false e' he') _ _ (Or.inr rfl) (Or.inr rfl) hl
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨e', he', hr, hl⟩ := h
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · exact hL e e' he (hpre e' he') _ _ (Or.inl rfl) (Or.inr rfl) hl
  · rw [anchorB_map hK T e]
    exact h

theorem walkB_map (hK : KeepsShape F) (first : Bool) :
    ∀ pre l : List Entry, (∀ e ∈ pre, P e) → (∀ e ∈ l, P e) → walkB T first pre l = true →
      walkB (fun b f l => (T b f l).map F) first (pre.map F) (l.map F) = true
  | _, [], _, _, _ => rfl
  | pre, e :: rest, hpre, hl, h => by
    simp only [walkB, Bool.and_eq_true] at h
    simp only [List.map_cons, walkB, Bool.and_eq_true]
    refine ⟨parentB_map hP hL hK first pre e hpre (hl e List.mem_cons_self) h.1, ?_⟩
    have ih := walkB_map hK first (e :: pre) rest
      (fun e' he' => by
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hl _ List.mem_cons_self
        · exact hpre e' he')
      (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) h.2
    simpa only [List.map_cons] using ih

theorem bridgeB_map (hK : KeepsShape F) (l : List Entry) (hl : ∀ e ∈ l, P e)
    (h : bridgeB l = true) : bridgeB (l.map F) = true := by
  simp only [bridgeB, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨eB, hB, hr, eA, hA, hr', k, hk, hlk⟩ := h
  refine ⟨F eB, List.mem_map_of_mem hB, by rw [hK.route]; exact hr, F eA,
    List.mem_map_of_mem hA, by rw [hK.route]; exact hr', k, hk, ?_⟩
  exact hL eB eA (hl _ hB) (hl _ hA) k 0 (Or.inl rfl) (Or.inl hr) hlk

/-- **The template checks carry over along a map that keeps the shape and the used links.** -/
theorem checksB_map (hK : KeepsShape F) (hT : checksB T = true) :
    checksB (fun b f l => (T b f l).map F) = true := by
  unfold checksB
  rw [Bool.and_eq_true]
  constructor
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun l => ?_
    have h := checks_template hT b f l
    unfold templateB at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [nodupB_map hK]
      exact h.1.1.1.1.1
    · exact walkB_map hP hL hK f [] (T b f l) (by simp) (hP b f l) h.1.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.2
    · cases l
      · rfl
      · have hb : bridgeB (T b f true) = true := by simpa using h.1.2
        simpa using bridgeB_map hP hL hK (T b f true) (hP b f true) hb
    · simpa only [List.isEmpty_map] using h.2
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun b' => (allBool_iff _).mpr fun l' => ?_
    dsimp only
    rw [adjB_map hK]
    exact checks_adj hT b f b' l'

end MapChecks

theorem headFix_keeps : KeepsShape headFix where
  x e := by unfold headFix; split_ifs <;> rfl
  y e := by unfold headFix; split_ifs <;> rfl
  z e := by unfold headFix; split_ifs <;> rfl
  route e := by unfold headFix; split_ifs <;> rfl
  pd e := by unfold headFix; split_ifs <;> rfl
  prev e := by unfold headFix; split_ifs <;> rfl

/-- `headFix` changes no face code but `zm` (index `4`). -/
theorem headFix_code (e : Entry) (j : ℕ) (hj : j ≠ 4) : (headFix e).code j = e.code j := by
  unfold headFix
  split_ifs
  · match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, h => exact absurd rfl h
    | n + 5, _ => rfl
  · rfl

/-- **Coordinate bounds of every branch-template entry.** -/
theorem branchTemplates_bounds : ∀ b f l : Bool, ∀ e ∈ branchTemplates b f l,
    -41 ≤ e.x ∧ e.x ≤ 32 ∧ -39 ≤ e.y ∧ e.y ≤ 25 ∧ -1 ≤ e.z ∧ e.z ≤ 18 ∧ e.z ≠ -14 ∧
      (e.x = -41 → e.y = -39 → e = headEntry) := by
  decide +kernel

/-- The links the checks use are kept by `headFix`. -/
theorem headFix_link (e e' : Entry) (he : ∃ b f l, e ∈ tdnTemplates b f l)
    (he' : ∃ b f l, e' ∈ tdnTemplates b f l) (k : ℕ) (s : ℤ) (hs : s = 0 ∨ s = 32)
    (hk : e.route = true ∨ k = e.pd) (h : linkB e e' k s = true) :
    linkB (headFix e) (headFix e') k s = true := by
  have hB : ∀ e, (∃ b f l, e ∈ tdnTemplates b f l) →
      -41 ≤ e.x ∧ (e.x = -41 → e.y = -39 → headFix e = headEntry) := by
    rintro e ⟨b, f, l, hm⟩
    have := branchTemplates_bounds b f l (headFix e) (List.mem_map_of_mem hm)
    rw [headFix_keeps.x, headFix_keeps.y] at this
    exact ⟨this.1, this.2.2.2.2.2.2.2⟩
  rw [linkB_iff] at h ⊢
  obtain ⟨hk6, hx, hy, hz, hc0, hc⟩ := h
  rw [headFix_keeps.x, headFix_keeps.x, headFix_keeps.y, headFix_keeps.y, headFix_keeps.z,
    headFix_keeps.z]
  -- the code of `e` across `k`
  have hck : (headFix e).code k = e.code k := by
    by_cases h4 : k = 4
    · subst h4
      by_cases hH : e.x = -41 ∧ e.y = -39
      · have hE := (hB e he).2 hH.1 hH.2
        have hpd : e.pd = 3 := by rw [← headFix_keeps.pd, hE] <;> rfl
        have hr : e.route = false := by rw [← headFix_keeps.route, hE] <;> rfl
        rcases hk with hk | hk
        · rw [hr] at hk; exact absurd hk (by decide)
        · omega
      · unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · exact headFix_code e k h4
  -- the code of `e'` across `opp k`
  have hck' : (headFix e').code (opp k) = e'.code (opp k) := by
    by_cases h5 : k = 5
    · subst h5
      by_cases hH : e'.x = -41 ∧ e'.y = -39
      · exfalso
        have hE' := (hB e' he').2 hH.1 hH.2
        have hz' : e'.z = 7 := by rw [← headFix_keeps.z, hE'] <;> rfl
        have d1 : dx 5 = 0 := rfl
        have d2 : dy 5 = 0 := rfl
        have d3 : dz 5 = 1 := rfl
        have hlo := (hB e he).1
        have hex : e.x = -41 := by rcases hs with rfl | rfl <;> omega
        have hE := (hB e he).2 hex (by omega)
        have hz7 : e.z = 7 := by rw [← headFix_keeps.z, hE] <;> rfl
        omega
      · show (headFix e').code 4 = e'.code 4
        unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · apply headFix_code
      intro h4
      apply h5
      interval_cases k <;> simp_all [opp]
  exact ⟨hk6, hx, hy, hz, by rw [hck]; exact hc0, by rw [hck, hck']; exact hc⟩

/-- The eight template checks hold for the branch-head templates: carried over from the
committed `Tile.Construction.Seed.ColumnsTdn.templates_checks` along `headFix`. -/
theorem branchTemplates_checks : checksB branchTemplates = true :=
  checksB_map (F := headFix) (T := tdnTemplates) (P := fun e => ∃ b f l, e ∈ tdnTemplates b f l)
    (fun b f l e he => ⟨b, f, l, he⟩) headFix_link headFix_keeps
        Tile.Construction.Seed.ColumnsTdn.templates_checks

end Tile.Construction.Seed.MacroSeedBranch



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

-- source: Tile.Simulation.PlatformIndex
section

namespace Tile

namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

namespace PlatformTileIndex

variable {platform : TilePlatform d Label}

@[simp]
theorem tileOf_idOf (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.tileOf (index.idOf tile htile) = tile :=
  Fintype.choose_spec (fun i => index.tileOf i = tile)
    (index.existsUnique_tileOf htile)

@[simp]
theorem idOf_tileOf (index : PlatformTileIndex platform)
    (i : Fin index.tileCount) :
    index.idOf (index.tileOf i) (index.tileOf_mem i) = i :=
  index.tileOf_injective (index.tileOf_idOf (index.tileOf_mem i))

theorem symbolOf_some_of_mem (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.symbolOf (some tile) = (index.idOf tile htile).succ := dif_pos htile

/-- One-sided compatibility of cell symbols with content extension: an
extended cell either had symbol `0` before, or keeps its symbol exactly.
Occupied cells are immutable under extension, and foreign or empty cells
start at symbol `0`, so no extension can change a nonzero symbol. -/
theorem symbolOf_extends (index : PlatformTileIndex platform)
    {before after : Option (TileType d (GluePort Label))}
    (h : ∀ tile, before = some tile → after = some tile) :
    index.symbolOf before = 0 ∨
      index.symbolOf after = index.symbolOf before := by
  cases before with
  | none => exact Or.inl rfl
  | some tile =>
      right
      rw [h tile rfl]

end PlatformTileIndex

end Simulation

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

-- source: Tile.Simulation.ProgramData
section

namespace Tile

namespace Blocks

namespace Representation

end Representation

end Blocks

namespace Simulation

open ATAM

universe v

namespace SeedPlacementCode

end SeedPlacementCode

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- Seed decoding depends only on the serialized placement list, not on the
program's scale predicate or decoder rows.  This theorem is the public opacity
boundary for transporting physical seed proofs between compiler variants. -/
theorem decodeSeed_eq_of_seed_eq {first second : ProgramData}
    (index : PlatformTileIndex platform) (hseed : first.seed = second.seed) :
    first.decodeSeed index = second.decodeSeed index := by
  unfold decodeSeed
  rw [hseed]

/-- Seed validity is invariant under replacement of decoder rows: only the
serialized seed list and its deterministic decoded configuration occur in the
contract.  Factoring this transport over abstract programs prevents enormous
concrete decoder terms from entering downstream seed proofs. -/
theorem SeedValid.transport
    (index : PlatformTileIndex platform)
    {first second : ProgramData} {temperature : ℕ}
    (hvalid : first.SeedValid index temperature)
    (hseed : first.seed = second.seed)
    (hdecode : first.decodeSeed index = second.decodeSeed index) :
    second.SeedValid index temperature := by
  refine
    { coords_length := ?_
      tileId_lt := ?_
      positions_nodup := ?_
      isAssembly := ?_
      stable := ?_ }
  · intro entry hmem
    apply hvalid.coords_length entry
    rwa [hseed]
  · intro entry hmem
    apply hvalid.tileId_lt entry
    rwa [hseed]
  · rw [← hseed]
    exact hvalid.positions_nodup
  · rw [← hdecode]
    exact hvalid.isAssembly
  · rw [← hdecode]
    exact hvalid.stable

end ProgramData

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- The rank always addresses a complete table. -/
theorem blockRank_lt (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    index.blockRank scale content < index.tableLength scale :=
  (finFunctionFinEquiv _).isLt

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Simulation.CanonicalSeedSerialization
section

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace CanonicalTargetCode

open ATAM

variable {d : ℕ}

theorem seed_ne_nil_of_valid {code : CanonicalTargetCode d}
    (hvalid : code.Valid) : code.seed ≠ [] := by
  intro hnil
  rcases hvalid.seed_isAssembly.nonempty with ⟨p, hp⟩
  have hpvalue : code.decodeSeed p ≠ none := hp
  simp [decodeSeed, hnil] at hpvalue

@[simp] theorem withSeed_glueStrengths (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).glueStrengths = code.glueStrengths := rfl

@[simp] theorem withSeed_tiles (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).tiles = code.tiles := rfl

@[simp] theorem withSeed_seed (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).seed = seed := rfl

@[simp] theorem withSeed_temperature (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).temperature = code.temperature := rfl

@[simp] theorem withSeed_decodeTile (code : CanonicalTargetCode d)
    (seed : List SeedEntry) (tile : TileCode) :
    (code.withSeed seed).decodeTile tile = code.decodeTile tile := rfl

@[simp] theorem withSeed_tileOfId (code : CanonicalTargetCode d)
    (seed : List SeedEntry) (tileId : ℕ) :
    (code.withSeed seed).tileOfId tileId = code.tileOfId tileId := rfl

@[simp] theorem withSeed_tileFinset (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).tileFinset = code.tileFinset := rfl

@[simp] theorem canonicalizeSeed_seed (code : CanonicalTargetCode d) :
    code.canonicalizeSeed.seed = code.canonicalSeed := rfl

theorem withSeed_singleton_decodeSeed_eq_raw
    (code : CanonicalTargetCode d) (entry : SeedEntry) :
    (code.withSeed [entry]).decodeSeed =
      ATAM.System.SingletonRoot.raw
        (entry.1.decode d) (code.tileOfId entry.2) := by
  funext p
  by_cases hposition : entry.1.decode d = p
  · subst p
    simp [decodeSeed, ATAM.System.SingletonRoot.raw,
      Configuration.place]
    rfl
  · simp [decodeSeed, ATAM.System.SingletonRoot.raw,
      Configuration.place, hposition, Ne.symm hposition]
    rfl

end CanonicalTargetCode

end Simulation

end Tile



end

-- source: Tile.Simulation.ProgramDecoderCertificate
section

namespace Tile

namespace Simulation

namespace ProgramData

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

@[simp]
theorem blockRankFin_val (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    (blockRankFin index scale content : ℕ) =
      index.blockRank scale content := rfl

@[simp]
theorem symbolsAtRank_blockRankFin (index : PlatformTileIndex platform)
    (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    symbolsAtRank index scale (blockRankFin index scale content) =
      fun cell : Fin ((scale : ℕ) ^ d) =>
        index.symbolOf (content (finFunctionFinEquiv.symm cell)) :=
  Equiv.symm_apply_apply finFunctionFinEquiv _

@[simp]
theorem symbolOf_contentOfRank (index : PlatformTileIndex platform)
    (scale : ℕ+) (rank : Fin (index.tableLength scale))
    (offset : Blocks.Offset d scale) :
    index.symbolOf (contentOfRank index scale rank offset) =
      symbolsAtRank index scale rank (finFunctionFinEquiv offset) := by
  let symbol :=
    symbolsAtRank index scale rank (finFunctionFinEquiv offset)
  change index.symbolOf
      (Fin.cases none (fun tileId => some (index.tileOf tileId)) symbol) =
    symbol
  refine Fin.cases ?_ (fun tileId => ?_) symbol
  · exact index.symbolOf_none
  · simpa using index.symbolOf_some_of_mem (index.tileOf_mem tileId)

/-- Canonical realization is a right inverse of finite ranking. -/
@[simp]
theorem blockRankFin_contentOfRank (index : PlatformTileIndex platform)
    (scale : ℕ+) (rank : Fin (index.tableLength scale)) :
    blockRankFin index scale (contentOfRank index scale rank) = rank := by
  unfold blockRankFin
  have hfunctions : (fun cell => index.symbolOf
      (contentOfRank index scale rank (finFunctionFinEquiv.symm cell))) =
      finFunctionFinEquiv.symm rank := by
    funext cell
    change index.symbolOf
        (contentOfRank index scale rank (finFunctionFinEquiv.symm cell)) =
      symbolsAtRank index scale rank cell
    rw [symbolOf_contentOfRank]
    simp
  exact (congrArg finFunctionFinEquiv hfunctions).trans
    (finFunctionFinEquiv.apply_symm_apply rank)

/-- The abstract rank order is physically realizable as a genuine content
extension. -/
theorem contentOfRank_mono (index : PlatformTileIndex platform)
    (scale : ℕ+) {small large : Fin (index.tableLength scale)}
    (hextends : RankExtends index scale small large) :
    Configuration.IsSubconfiguration
      (contentOfRank index scale small)
      (contentOfRank index scale large) := by
  intro offset tile htile
  rcases hextends (finFunctionFinEquiv offset) with hzero | hsame
  · simp [contentOfRank, hzero] at htile
  · simpa [contentOfRank, hsame] using htile

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Simulation.SeedListReplay
section

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace SeedListReplay

open ATAM Geometry

universe v

noncomputable section

theorem mem_dirs {d : ℕ} (e : Direction d) : e ∈ dirs d := by
  unfold dirs
  rw [List.mem_flatMap]
  refine ⟨e.axis, List.mem_finRange _, ?_⟩
  cases e with
  | mk a s => cases s <;> simp

theorem samePos_iff {d : ℕ} (e c : SeedPlacementCode) :
    samePos d e c = true ↔ e.position d = c.position d := by
  unfold samePos SeedPlacementCode.position
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h
    funext i
    exact h i i.2
  · intro h i hi
    exact congrFun h ⟨i, hi⟩

theorem find_pos_eq {d : ℕ} (L : List SeedPlacementCode) (c : SeedPlacementCode) :
    (L.find? fun e => decide (e.position d = c.position d)) = lookupAt d L c := by
  unfold lookupAt
  congr 1
  funext e
  rw [Bool.eq_iff_iff, decide_eq_true_iff, samePos_iff]

theorem lookupAt_eq_none_iff {d : ℕ} (L : List SeedPlacementCode) (c : SeedPlacementCode) :
    lookupAt d L c = none ↔ ∀ e ∈ L, e.position d ≠ c.position d := by
  unfold lookupAt
  rw [List.find?_eq_none]
  refine forall_congr' fun e => forall_congr' fun _ => ?_
  rw [samePos_iff]

theorem getD_ofFn {d : ℕ} (f : Fin d → ℤ) (i : Fin d) : (List.ofFn f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rfl

theorem position_posCode {d : ℕ} (p : Position d) (t : ℕ) :
    (⟨posCode p, t⟩ : SeedPlacementCode).position d = p := by
  funext i
  exact getD_ofFn p i

theorem nbCode_position {d : ℕ} (c : SeedPlacementCode) (e : Direction d) :
    (nbCode d c e).position d = Position.translate e.step (c.position d) := by
  funext i
  exact getD_ofFn _ i

variable {d : ℕ} {Label : Type v} [DecidableEq Label] {platform : TilePlatform d Label}

theorem cfg_apply (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (p : Position d) :
    cfg index L p = (L.find? fun e => decide (e.position d = p)).map
      fun e => index.decodeTileId e.tileId := by
  unfold cfg ProgramData.decodeSeed
  dsimp only
  split <;> simp_all

theorem cfg_position (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (c : SeedPlacementCode) :
    cfg index L (c.position d) = (lookupAt d L c).map fun e => index.decodeTileId e.tileId := by
  rw [cfg_apply, find_pos_eq]

/-- A program's decoded seed is the decoded configuration of its list. -/
theorem decodeSeed_eq_cfg (index : PlatformTileIndex platform) (program : ProgramData) :
    program.decodeSeed index = cfg index program.seed := rfl

/-- Appending a placement at a vacant cell places its tile there. -/
theorem cfg_append_single (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (c : SeedPlacementCode) (hvac : lookupAt d L c = none) :
    cfg index (L ++ [c]) =
      (cfg index L).place (c.position d) (index.decodeTileId c.tileId) := by
  funext q
  rw [cfg_apply, List.find?_append]
  by_cases hq : q = c.position d
  · subst hq
    rw [Configuration.place_same, find_pos_eq L c, hvac, Option.none_or,
      List.find?_cons_of_pos (by simp)]
    rfl
  · rw [Configuration.place_of_ne _ _ hq, cfg_apply]
    cases hL : L.find? (fun e => decide (e.position d = q)) with
    | some e => rfl
    | none =>
        have hc : decide (c.position d = q) = false := decide_eq_false (Ne.symm hq)
        rw [Option.none_or, List.find?_cons, hc]
        rfl

theorem attachB_spec {index : PlatformTileIndex platform} {L : List SeedPlacementCode}
    {c : SeedPlacementCode} (h : attachB index L c = true) :
    lookupAt d L c = none ∧ c.tileId < index.tileCount ∧ c.coords.length = d ∧
      ∃ e, nbOK index L c e = true := by
  unfold attachB at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq,
    List.any_eq_true] at h
  obtain ⟨⟨⟨hvac, hlt⟩, hlen⟩, e, -, he⟩ := h
  exact ⟨hvac, hlt, hlen, e, he⟩

section Run

variable (S : System d Label) (hglue : S.glue = platform.glue)
  (htiles : S.tileSet = platform.tileSet) (htemp : S.temperature = 1)

include hglue htiles htemp

theorem canAttach_of_attachB (index : PlatformTileIndex platform)
    {L : List SeedPlacementCode} {c : SeedPlacementCode} (st : S.State)
    (hst : st.1 = cfg index L) (h : attachB index L c = true) :
    S.CanAttach st (c.position d) (index.decodeTileId c.tileId) := by
  obtain ⟨hvac, hlt, -, e, he⟩ := attachB_spec h
  refine ⟨htiles ▸ index.decodeTileId_mem hlt, ?_⟩
  rw [htemp, hglue, enabledAt_one_iff, hst]
  refine ⟨?_, e, ?_⟩
  · show cfg index L (c.position d) = none
    rw [cfg_position, hvac]
    rfl
  · unfold SupportingSide contribution
    rw [← nbCode_position, cfg_position]
    unfold nbOK at he
    cases hl : lookupAt d L (nbCode d c e) with
    | none =>
        rw [hl] at he
        exact absurd he (by simp)
    | some u =>
        rw [hl] at he
        unfold bondB at he
        exact of_decide_eq_true he

/-- **Soundness.** A valid history replays as a genuine run ending at the decoded
appended list. -/
theorem run_of_valid (index : PlatformTileIndex platform) :
    ∀ (h L : List SeedPlacementCode) (st : S.State), st.1 = cfg index L →
      valid index L h = true →
      ∃ fin : S.State, S.PlacementRun st (placements S index h) fin ∧
        fin.1 = cfg index (L ++ h)
  | [], L, st, hst, _ => ⟨st, System.PlacementRun.nil st, by rw [hst, List.append_nil]⟩
  | c :: h, L, st, hst, hv => by
      simp only [valid, Bool.and_eq_true] at hv
      have hA := canAttach_of_attachB S hglue htiles htemp index st hst hv.1
      have hvac := (attachB_spec hv.1).1
      obtain ⟨fin, hrun, hfin⟩ := run_of_valid index h (L ++ [c])
        (S.attachState st (c.position d) (index.decodeTileId c.tileId) hA)
        (by rw [S.attachState_val, hst, cfg_append_single index L c hvac]) hv.2
      refine ⟨fin, System.PlacementRun.cons hA hrun, ?_⟩
      rw [hfin, List.append_assoc]
      rfl

end Run

section Complete

variable (S : System d Label) (hglue : S.glue = platform.glue)
  (htiles : S.tileSet = platform.tileSet) (htemp : S.temperature = 1)

include hglue htiles htemp

omit htiles in
theorem attachB_of_canAttach (index : PlatformTileIndex platform)
    {L : List SeedPlacementCode} (st : S.State) (hst : st.1 = cfg index L)
    {p : Position d} {i : Fin index.tileCount}
    (hA : S.CanAttach st p (index.tileOf i)) :
    attachB index L ⟨posCode p, i.1⟩ = true := by
  obtain ⟨-, hen⟩ := hA
  rw [htemp, hglue, enabledAt_one_iff, hst] at hen
  obtain ⟨hvac, e, he⟩ := hen
  have hpos := position_posCode p i.1
  unfold attachB
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq,
    List.any_eq_true]
  refine ⟨⟨⟨?_, i.2⟩, ?_⟩, e, mem_dirs e, ?_⟩
  · have h0 : cfg index L ((⟨posCode p, i.1⟩ : SeedPlacementCode).position d) = none := by
      rw [hpos]; exact hvac
    rw [cfg_position] at h0
    cases hl : lookupAt d L ⟨posCode p, i.1⟩ with
    | none => rfl
    | some u => rw [hl] at h0; exact absurd h0 (by simp)
  · exact List.length_ofFn
  · unfold SupportingSide contribution at he
    rw [← hpos, ← nbCode_position, cfg_position] at he
    unfold nbOK
    cases hl : lookupAt d L (nbCode d ⟨posCode p, i.1⟩ e) with
    | none =>
        rw [hl] at he
        exact absurd he (by simp)
    | some u =>
        rw [hl] at he
        unfold bondB
        rw [index.decodeTileId_of_lt i.2]
        exact decide_eq_true he

/-- **Completeness.** Every genuine run from `cfg index L` is the replay of a
valid history encoding the run's own cells. -/
theorem valid_of_run (index : PlatformTileIndex platform) :
    ∀ {st fin : S.State} {pls : List S.Placement}, S.PlacementRun st pls fin →
      ∀ L : List SeedPlacementCode, st.1 = cfg index L →
        ∃ h : List SeedPlacementCode, h.length = pls.length ∧ valid index L h = true ∧
          cfg index (L ++ h) = fin.1 ∧
          ∀ c ∈ h, (∃ pl ∈ pls, c.coords = posCode pl.position) ∧
            c.tileId < index.tileCount := by
  intro st fin pls run
  induction run with
  | nil state =>
      intro L hst
      exact ⟨[], rfl, rfl, by rw [List.append_nil, hst], by simp⟩
  | @cons before finish placement rest enabled tail ih =>
      intro L hst
      have hmem : placement.tile ∈ platform.tileSet := htiles ▸ enabled.1
      obtain ⟨i, hi⟩ := index.tileOf_surjective placement.tile hmem
      have hA : S.CanAttach before placement.position (index.tileOf i) := hi ▸ enabled
      have hatt := attachB_of_canAttach S hglue htemp index before hst hA
      have hvac := (attachB_spec hatt).1
      have hnext : (S.attachState before placement.position placement.tile enabled).1 =
          cfg index (L ++ [⟨posCode placement.position, i.1⟩]) := by
        rw [S.attachState_val, hst, cfg_append_single index L _ hvac, position_posCode,
          index.decodeTileId_of_lt i.2, hi]
      obtain ⟨h, hlen, hv, hcfg, hcodes⟩ := ih (L ++ [⟨posCode placement.position, i.1⟩]) hnext
      refine ⟨⟨posCode placement.position, i.1⟩ :: h, by simp [hlen], ?_, ?_, ?_⟩
      · simp only [valid, Bool.and_eq_true]
        exact ⟨hatt, hv⟩
      · rw [← hcfg, List.append_assoc]
        rfl
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨⟨placement, List.mem_cons_self .., rfl⟩, i.2⟩
        · obtain ⟨⟨pl, hpl, hcp⟩, hlt⟩ := hcodes c hc
          exact ⟨⟨pl, List.mem_cons_of_mem _ hpl, hcp⟩, hlt⟩

end Complete

theorem valid_invariant (index : PlatformTileIndex platform) :
    ∀ (h L : List SeedPlacementCode), valid index L h = true →
      ((L.map fun e => e.position d).Nodup → ((L ++ h).map fun e => e.position d).Nodup) ∧
      ∀ c ∈ h, c.coords.length = d ∧ c.tileId < index.tileCount
  | [], L, _ => ⟨by simp, by simp⟩
  | c :: h, L, hv => by
      simp only [valid, Bool.and_eq_true] at hv
      obtain ⟨hvac, hlt, hlen, -⟩ := attachB_spec hv.1
      obtain ⟨hnd, hall⟩ := valid_invariant index h (L ++ [c]) hv.2
      refine ⟨fun hL => ?_, ?_⟩
      · have hL' : ((L ++ [c]).map fun e => e.position d).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hL, List.nodup_singleton _, ?_⟩
          intro a ha b hb
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
          rw [hb]
          exact (lookupAt_eq_none_iff L c).1 hvac e he
        have := hnd hL'
        rwa [List.append_assoc] at this
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hlen, hlt⟩
        · exact hall x hx

end

end SeedListReplay

end Simulation

end Tile



end

-- source: Tile.Simulation.CanonicalSingletonRoot
section

set_option autoImplicit false

namespace Tile.Simulation.CanonicalSingletonRoot

open Tile.ATAM

attribute [local irreducible] CanonicalTargetCode.tileFinset
  CanonicalTargetCode.decodeSeed

theorem rootCode_singleton (code : CanonicalTargetCode 2) :
    (rootCode code).seed.length = 1 := rfl

theorem rootEntry_mem (code : CanonicalTargetCode 2)
    (hcode : code.Valid) :
    rootEntry code ∈ code.seed := by
  cases hs : code.seed with
  | nil =>
      exact (CanonicalTargetCode.seed_ne_nil_of_valid hcode hs).elim
  | cons entry tail =>
      simp [rootEntry, hs]

/-- The first supplied entry is literally present in the decoded seed. -/
theorem seed_rootEntry (code : CanonicalTargetCode 2)
    (hcode : code.Valid) :
    code.decodeSeed ((rootEntry code).1.decode 2) =
      some (code.tileOfId (rootEntry code).2) := by
  cases hs : code.seed with
  | nil =>
      exact (CanonicalTargetCode.seed_ne_nil_of_valid hcode hs).elim
  | cons entry tail =>
      simp [rootEntry, CanonicalTargetCode.decodeSeed, hs]

/-- The decoded singleton contains the original full tile at its root. -/
theorem rootCode_decodeSeed (code : CanonicalTargetCode 2) :
    (rootCode code).decodeSeed =
      System.SingletonRoot.raw
        ((rootEntry code).1.decode 2)
        (code.tileOfId (rootEntry code).2) :=
  code.withSeed_singleton_decodeSeed_eq_raw (rootEntry code)

/-- Literal seed replacement preserves the decoded inventory. -/
theorem rootCode_tileFinset (code : CanonicalTargetCode 2) :
    (rootCode code).tileFinset = code.tileFinset :=
  code.withSeed_tileFinset [rootEntry code]

theorem rootCode_valid (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (h1 : code.temperature = 1) :
    (rootCode code).Valid := by
  have hroot : rootEntry code ∈ code.seed := rootEntry_mem code hcode
  refine
    { faces_length := ?_
      glue_lt := ?_
      coords_length := ?_
      tileId_lt := ?_
      tiles_nodup := ?_
      seed_positions_nodup := ?_
      temperature_pos := ?_
      seed_isAssembly := ?_
      seed_stable := ?_ }
  · simpa [rootCode] using hcode.faces_length
  · simpa [rootCode] using hcode.glue_lt
  · intro entry hentry
    have heq : entry = rootEntry code := by
      simpa [rootCode, rootEntry] using hentry
    subst entry
    exact hcode.coords_length _ hroot
  · intro entry hentry
    have heq : entry = rootEntry code := by
      simpa [rootCode, rootEntry] using hentry
    subst entry
    exact hcode.tileId_lt _ hroot
  · change (code.tiles.map code.decodeTile).Nodup
    exact hcode.tiles_nodup
  · simp [rootCode]
  · exact hcode.temperature_pos
  · rw [rootCode_decodeSeed]
    exact System.SingletonRoot.raw_isAssembly _ _
  · rw [rootCode_decodeSeed]
    rw [show (rootCode code).temperature = 1 from h1]
    exact stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected
        (rootCode code).gluePhysics.interactionLaw
        ((rootEntry code).1.decode 2)
        (code.tileOfId (rootEntry code).2))

theorem system_eq_of_fields
    {Label : Type*} [DecidableEq Label]
    (first second : System 2 Label)
    (hglue : first.glue = second.glue)
    (htiles : first.tileSet = second.tileSet)
    (hseed : first.seed = second.seed)
    (htemperature : first.temperature = second.temperature) :
    first = second := by
  cases first
  cases second
  simp only [System.mk.injEq]
  exact ⟨hglue, htiles, hseed, htemperature⟩

/-- The syntax-built root is the semantic singleton root at the actual head. -/
theorem rootCode_system (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (h1 : code.temperature = 1) :
    (rootCode code).system (rootCode_valid code hcode h1) =
      System.SingletonRoot.system (code.system hcode)
        (show (code.system hcode).TemperatureOne from h1)
        (root := (rootEntry code).1.decode 2)
        (rootTile := code.tileOfId (rootEntry code).2)
        (seed_rootEntry code hcode) := by
  apply system_eq_of_fields
  · rfl
  · change (rootCode code).tileFinset = code.tileFinset
    exact rootCode_tileFinset code
  · exact rootCode_decodeSeed code
  · rfl

theorem rootCode_recovery (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (h1 : code.temperature = 1) :
    ∃ a :
        ((rootCode code).system
          (rootCode_valid code hcode h1)).State,
      a.1 = code.decodeSeed ∧
      ((rootCode code).system
        (rootCode_valid code hcode h1)).FiniteProduces
        ((rootCode code).system
          (rootCode_valid code hcode h1)).seedState a ∧
      ∃ hf : a.1.support.Finite,
        ((rootCode code).system
          (rootCode_valid code hcode h1)).reseed a hf =
          code.system hcode := by
  let P : System 2 code.Label → Prop := fun T =>
    ∃ a : T.State,
      a.1 = code.decodeSeed ∧
      T.FiniteProduces T.seedState a ∧
      ∃ hf : a.1.support.Finite, T.reseed a hf = code.system hcode
  change P ((rootCode code).system (rootCode_valid code hcode h1))
  rw [rootCode_system code hcode h1]
  exact ⟨
    System.SingletonRoot.originalSeedState
      (code.system hcode)
      (show (code.system hcode).TemperatureOne from h1)
      (root := (rootEntry code).1.decode 2)
      (rootTile := code.tileOfId (rootEntry code).2)
      (seed_rootEntry code hcode),
    rfl,
    System.SingletonRoot.system_finiteProduces_originalSeed
      (code.system hcode)
      (show (code.system hcode).TemperatureOne from h1)
      (root := (rootEntry code).1.decode 2)
      (rootTile := code.tileOfId (rootEntry code).2)
      (seed_rootEntry code hcode),
    code.decodeSeed_support_finite,
    System.SingletonRoot.reseed_originalSeed_eq
      (code.system hcode)
      (show (code.system hcode).TemperatureOne from h1)
      (root := (rootEntry code).1.decode 2)
      (rootTile := code.tileOfId (rootEntry code).2)
      (seed_rootEntry code hcode)
      code.decodeSeed_support_finite⟩

end Tile.Simulation.CanonicalSingletonRoot



end

-- source: Tile.Simulation.ProgramNormalization
section

namespace Tile

namespace Simulation

open ATAM

universe v

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- Cellwise description of `normalize`: symbol `0` becomes vacant, symbol
`i + 1` becomes platform tile `i`. -/
theorem normalize_apply (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label)))
    (offset : Blocks.Offset d scale) :
    normalize index scale content offset =
      Fin.cases none (fun tileId => some (index.tileOf tileId))
        (index.symbolOf (content offset)) := by
  have h := congrFun (symbolsAtRank_blockRankFin index scale content)
    (finFunctionFinEquiv offset)
  simp only [Equiv.symm_apply_apply] at h
  dsimp only [normalize, contentOfRank]
  rw [h]

/-- Normalization does not change the table rank. -/
@[simp]
theorem blockRankFin_normalize (index : PlatformTileIndex platform)
    (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    blockRankFin index scale (normalize index scale content) =
      blockRankFin index scale content :=
  blockRankFin_contentOfRank index scale _

/-- A content extension induces the rank-extension order at any scale. -/
theorem rankExtends_of_subconfiguration (index : PlatformTileIndex platform)
    (scale : ℕ+)
    {small large : Blocks.Content d scale (TileType d (GluePort Label))}
    (hsub : Configuration.IsSubconfiguration small large) :
    RankExtends index scale (blockRankFin index scale small)
      (blockRankFin index scale large) := by
  intro cell
  simp only [symbolsAtRank_blockRankFin]
  apply index.symbolOf_extends
  intro tile htile
  exact hsub (finFunctionFinEquiv.symm cell) tile htile

/-- Normalization is monotone under arbitrary raw content extension. -/
theorem normalize_mono (index : PlatformTileIndex platform) (scale : ℕ+)
    {small large : Blocks.Content d scale (TileType d (GluePort Label))}
    (hsub : Configuration.IsSubconfiguration small large) :
    Configuration.IsSubconfiguration (normalize index scale small)
      (normalize index scale large) :=
  contentOfRank_mono index scale
    (rankExtends_of_subconfiguration index scale hsub)

/-- Normalization is the identity on contents that use only the platform. -/
theorem normalize_eq (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label)))
    (hcontent : UsesOnly platform.tileSet content) :
    normalize index scale content = content := by
  funext offset
  rw [normalize_apply]
  rcases hcell : content offset with _ | tile
  · simp
  · have hmem := hcontent offset tile hcell
    simp [index.symbolOf_some_of_mem hmem]

/-- Normalized contents use only the platform. -/
theorem normalize_usesOnly (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    UsesOnly platform.tileSet (normalize index scale content) := by
  intro offset tile htile
  rw [normalize_apply] at htile
  revert htile
  refine Fin.cases ?_ (fun tileId => ?_) (index.symbolOf (content offset))
  · intro htile
    simp at htile
  · intro htile
    simp only [Fin.cases_succ, Option.some.injEq] at htile
    rw [← htile]
    exact index.tileOf_mem tileId

/-- The table decoder cannot distinguish a content from its normalization. -/
theorem decodeBlock_normalize (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (content : Blocks.Content d program.scale (TileType d (GluePort Label))) :
    program.decodeBlock index code (normalize index program.scale content) =
      program.decodeBlock index code content := by
  have hrank : index.blockRank program.scale
      (normalize index program.scale content) =
        index.blockRank program.scale content := by
    rw [← blockRankFin_val, ← blockRankFin_val, blockRankFin_normalize]
  unfold decodeBlock
  rw [hrank]

end ProgramData

section Transport

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R R' : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

omit [DecidableEq TargetLabel] in
/-- Local decoders that agree on every inventory-only block content have the
same represented image of every legal simulator state. -/
theorem represented_eq_of_decode_eq_on
    (hdecode : ∀ B : Blocks.Content simulatorDim scale
        (TileType simulatorDim (GluePort SimulatorLabel)),
      UsesOnly simulator.tileSet B → R'.decode B = R.decode B)
    (source : simulator.State) :
    R'.represented slice source.1 = R.represented slice source.1 := by
  funext q
  simp only [Blocks.Representation.represented_apply]
  apply hdecode
  intro r tile htile
  exact source.2.1 _ tile htile

/-- **Transport of Definition 2.4.**  Agreement of represented images on all
legal simulator states carries every clause of `Simulates`: both image
equalities, clean mapping, follows, and the representative families of
models (the same families are reused). -/
theorem simulates_congr_on_states
    (heq : ∀ source : simulator.State,
      R'.represented slice source.1 = R.represented slice source.1)
    (hsim : Simulates R slice simulator target) :
    Simulates R' slice simulator target := by
  obtain ⟨⟨hprod, hterm, hclean⟩, hfollows, hmodels⟩ := hsim
  have hprod' : representedProducible R' slice simulator =
      representedProducible R slice simulator := by
    ext x
    simp only [representedProducible, Set.mem_ofPred_eq, heq]
  have hterm' : representedTerminal R' slice simulator =
      representedTerminal R slice simulator := by
    ext x
    simp only [representedTerminal, Set.mem_ofPred_eq, heq]
  refine ⟨⟨hprod'.trans hprod, hterm'.trans hterm, ?_⟩, ?_, ?_⟩
  · intro source hsource
    have hc := hclean source hsource
    unfold Blocks.Representation.MapsCleanly at hc ⊢
    rw [heq source]
    exact hc
  · intro before after hbefore hafter hproduces
    rw [heq before, heq after]
    exact hfollows hbefore hafter hproduces
  · intro alpha halpha
    obtain ⟨w⟩ := hmodels alpha halpha
    refine ⟨{ reps := w.reps, typed := ?_, forward := ?_, backward := ?_ }⟩
    · intro source hsource
      exact ⟨(w.typed source hsource).1,
        (heq source).trans (w.typed source hsource).2⟩
    · intro beta hbeta hab source hsource
      obtain ⟨finish, hfinish, hrep, hproduces⟩ :=
        w.forward hbeta hab source hsource
      exact ⟨finish, hfinish, (heq finish).trans hrep, hproduces⟩
    · intro beta hbeta hab before finish hbefore hfinish hproduces hb hf
      exact w.backward hbeta hab hbefore hfinish hproduces
        ((heq before).symm.trans hb) ((heq finish).symm.trans hf)

/-- Transport from agreement of the local decoders on inventory-only
contents. -/
theorem simulates_congr_on_usesOnly
    (hdecode : ∀ B : Blocks.Content simulatorDim scale
        (TileType simulatorDim (GluePort SimulatorLabel)),
      UsesOnly simulator.tileSet B → R'.decode B = R.decode B)
    (hsim : Simulates R slice simulator target) :
    Simulates R' slice simulator target :=
  simulates_congr_on_states (represented_eq_of_decode_eq_on hdecode) hsim

end Transport

end Simulation

end Tile



end

-- source: Tile.Simulation.SeedListSearch
section

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace SeedListSearch

open SeedListReplay BoundedLengthSearch

universe v

noncomputable section

theorem length_hist (E : List (List ℤ)) (N idx len : ℕ) : (hist E N idx len).length = len := by
  simp [hist]

theorem getD_idxOf {E : List (List ℤ)} {l : List ℤ} (hl : l ∈ E) : E.getD (E.idxOf l) [] = l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hl),
    List.getElem_idxOf]
  rfl

/-- Every admissible history has a number. -/
theorem exists_idx (E : List (List ℤ)) (N : ℕ) (h : List SeedPlacementCode)
    (hE : ∀ c ∈ h, c.coords ∈ E ∧ c.tileId < N) :
    ∃ idx < (E.length * N) ^ h.length, hist E N idx h.length = h := by
  have hbound : ∀ j : Fin h.length,
      E.idxOf h[j].coords * N + h[j].tileId < E.length * N := by
    intro j
    obtain ⟨hmem, hlt⟩ := hE h[j] (List.getElem_mem _)
    have hidx : E.idxOf h[j].coords < E.length := List.idxOf_lt_length_iff.2 hmem
    calc E.idxOf h[j].coords * N + h[j].tileId < E.idxOf h[j].coords * N + N := by omega
      _ = (E.idxOf h[j].coords + 1) * N := by ring
      _ ≤ E.length * N := Nat.mul_le_mul_right _ hidx
  let f : Fin h.length → Fin (E.length * N) := fun j =>
    ⟨E.idxOf h[j].coords * N + h[j].tileId, hbound j⟩
  refine ⟨finFunctionFinEquiv f, (finFunctionFinEquiv f).2, ?_⟩
  apply List.ext_getElem (length_hist _ _ _ _)
  intro j hj1 hj2
  obtain ⟨hmem, hlt⟩ := hE h[j] (List.getElem_mem _)
  have hN : 0 < N := by omega
  have hs : seqAt (E.length * N) (finFunctionFinEquiv f) j =
      E.idxOf h[j].coords * N + h[j].tileId :=
    seqAt_finFunctionFinEquiv f ⟨j, hj2⟩
  simp only [hist, List.getElem_map, List.getElem_range, histAt, hs]
  have hdiv : (E.idxOf h[j].coords * N + h[j].tileId) / N = E.idxOf h[j].coords := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (E.idxOf h[j].coords * N + h[j].tileId) % N = h[j].tileId := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hdiv, hmod, getD_idxOf hmem]

/-- Numbered histories stay in the envelope. -/
theorem hist_mem {E : List (List ℤ)} {N idx len : ℕ} (hidx : idx < (E.length * N) ^ len) :
    ∀ c ∈ hist E N idx len, c.coords ∈ E ∧ c.tileId < N := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  have hlen : 0 < len := by
    rw [List.mem_range] at hj
    omega
  have hA : 0 < E.length * N := by
    rcases Nat.eq_zero_or_pos (E.length * N) with h0 | h0
    · rw [h0, Nat.zero_pow hlen] at hidx
      omega
    · exact h0
  have hN : 0 < N := Nat.pos_of_mul_pos_left hA
  have hs : seqAt (E.length * N) idx j < E.length * N := Nat.mod_lt _ hA
  have hq : seqAt (E.length * N) idx j / N < E.length := by
    rw [Nat.div_lt_iff_lt_mul hN]
    exact hs
  refine ⟨?_, Nat.mod_lt _ hN⟩
  unfold histAt
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
  exact List.getElem_mem _

variable {d : ℕ} {Label : Type v} [DecidableEq Label] {platform : TilePlatform d Label}

/-- **Specification of the search.** -/
theorem grow_spec (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (E : List (List ℤ)) (accept : List SeedPlacementCode → Bool) (Lmax : ℕ)
    (h₀ : List SeedPlacementCode) (hv₀ : valid index L h₀ = true)
    (ha₀ : accept (L ++ h₀) = true)
    (hE₀ : ∀ c ∈ h₀, c.coords ∈ E ∧ c.tileId < index.tileCount) (hlen₀ : h₀.length ≤ Lmax) :
    ∃ h : List SeedPlacementCode, grow index L E accept Lmax = L ++ h ∧
      valid index L h = true ∧ accept (L ++ h) = true ∧
      (∀ c ∈ h, c.coords ∈ E ∧ c.tileId < index.tileCount) ∧
      ∀ h' : List SeedPlacementCode, valid index L h' = true → accept (L ++ h') = true →
        (∀ c ∈ h', c.coords ∈ E ∧ c.tileId < index.tileCount) → h'.length ≤ Lmax →
          h.length ≤ h'.length := by
  obtain ⟨idx₀, hidx₀, hh₀⟩ := exists_idx E index.tileCount h₀ hE₀
  have hsv₀ : searchValid index L E accept h₀.length idx₀ = true := by
    unfold searchValid
    rw [hh₀, hv₀, ha₀]
    rfl
  obtain ⟨len, idx, hsome, hidx, hsv, hmin⟩ :=
    leastLength_spec (E.length * index.tileCount) Lmax (searchValid index L E accept)
      hlen₀ hidx₀ hsv₀
  refine ⟨hist E index.tileCount idx len, ?_, ?_, ?_, hist_mem hidx, ?_⟩
  · unfold grow
    rw [hsome]
  · unfold searchValid at hsv
    exact (Bool.and_eq_true _ _ ▸ hsv).1
  · unfold searchValid at hsv
    exact (Bool.and_eq_true _ _ ▸ hsv).2
  · intro h' hv' ha' hE' hlen'
    obtain ⟨idx', hidx', hh'⟩ := exists_idx E index.tileCount h' hE'
    have hsv' : searchValid index L E accept h'.length idx' = true := by
      unfold searchValid
      rw [hh', hv', ha']
      rfl
    rw [length_hist]
    exact hmin h'.length idx' hlen' hidx' hsv'

end

end SeedListSearch

end Simulation

end Tile



end

-- source: Tile.Simulation.PlatformSymbolTable
section

namespace Tile

namespace Simulation

open ATAM

universe v

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

@[simp]
theorem readSymbol_zero {β : Type*} (index : PlatformTileIndex platform)
    (default : β) (f : TileType d (GluePort Label) → β) :
    index.readSymbol default f 0 = default := rfl

/-- Symbol `i + 1` reads the datum of platform tile `i`. -/
theorem readSymbol_succ {β : Type*} (index : PlatformTileIndex platform)
    (default : β) (f : TileType d (GluePort Label) → β)
    (i : Fin index.tileCount) :
    index.readSymbol default f (i.val + 1) = f (index.tileOf i) := by
  show (index.symbolTable f).getD i.val default = _
  simp [symbolTable, List.getD_eq_getElem?_getD]

/-- The symbol of an inventory tile reads that tile's datum. -/
theorem readSymbol_symbolOf_of_mem {β : Type*}
    (index : PlatformTileIndex platform) (default : β)
    (f : TileType d (GluePort Label) → β)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.readSymbol default f (index.symbolOf (some tile)).val = f tile := by
  rw [index.symbolOf_some_of_mem htile, Fin.val_succ, index.readSymbol_succ,
    index.tileOf_idOf]

/-- An empty cell reads the default. -/
@[simp]
theorem readSymbol_symbolOf_none {β : Type*}
    (index : PlatformTileIndex platform) (default : β)
    (f : TileType d (GluePort Label) → β) :
    index.readSymbol default f (index.symbolOf none).val = default := rfl

/-- The digit at a cell of a block rank is that cell's runtime symbol. -/
theorem symbolAt_blockRank (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label)))
    (offset : Blocks.Offset d scale) :
    index.symbolAt (index.blockRank scale content)
        (finFunctionFinEquiv offset) =
      (index.symbolOf (content offset)).val := by
  have h := finFunctionFinEquiv_symm_apply_val
    (finFunctionFinEquiv fun cell : Fin ((scale : ℕ) ^ d) =>
      index.symbolOf (content (finFunctionFinEquiv.symm cell)))
    (finFunctionFinEquiv offset)
  simp only [Equiv.symm_apply_apply] at h
  exact h.symm

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

@[simp]
theorem rowsOf_length (index : PlatformTileIndex platform) (scale : ℕ+)
    (row : ℕ → Option ℕ) :
    (rowsOf index scale row).length = index.tableLength scale := by
  simp [rowsOf]

theorem rowsOf_getD (index : PlatformTileIndex platform) (scale : ℕ+)
    (row : ℕ → Option ℕ) {rank : ℕ} (hrank : rank < index.tableLength scale) :
    (rowsOf index scale row).getD rank none = row rank := by
  simp [rowsOf, List.getD_eq_getElem?_getD, hrank]

/-- Every output of a generated table is an output of its rank decoder. -/
theorem mem_rowsOf (index : PlatformTileIndex platform) (scale : ℕ+)
    (row : ℕ → Option ℕ) {output : Option ℕ}
    (h : output ∈ rowsOf index scale row) :
    ∃ rank < index.tableLength scale, row rank = output := by
  simp only [rowsOf, List.mem_map, List.mem_range] at h
  exact h

/-- A program whose decoder is a generated table decodes a block by its rank
decoder at the block's rank. -/
theorem decodeBlock_of_rowsOf (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) (row : ℕ → Option ℕ)
    (hdecoder : program.decoder = rowsOf index program.scale row)
    (content : Blocks.Content d program.scale (TileType d (GluePort Label))) :
    program.decodeBlock index code content =
      decodeOutput code (row (index.blockRank program.scale content)) := by
  have hget : program.decoder.getD (index.blockRank program.scale content)
      none = row (index.blockRank program.scale content) := by
    rw [hdecoder]
    exact rowsOf_getD index program.scale row
      (index.blockRank_lt program.scale content)
  unfold decodeBlock
  rw [hget]
  rcases row (index.blockRank program.scale content) with _ | targetId
  · rfl
  · rfl

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Simulation.FiniteSeedGrow
section

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace FiniteSeedGrow

open ATAM Geometry SeedListReplay SeedListSearch

universe u v

noncomputable section

theorem mem_envFinset_of_posCode {d : ℕ} {E : List (List ℤ)} {p : Position d}
    (hp : posCode p ∈ E) : p ∈ envFinset d E := by
  unfold envFinset
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨posCode p, hp, position_posCode p 0⟩

variable {d t : ℕ} {Label : Type v} [DecidableEq Label] {TL : Type u} [DecidableEq TL]
  {platform : TilePlatform d Label}

theorem mem_support_cfg (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (p : Position d) :
    p ∈ (cfg index L).support ↔ ∃ e ∈ L, e.position d = p := by
  rw [Configuration.mem_support, cfg_apply]
  constructor
  · intro h
    cases hf : L.find? (fun e : SeedPlacementCode => decide (e.position d = p)) with
    | none => rw [hf] at h; exact absurd rfl h
    | some e =>
        have hp : decide (e.position d = p) = true :=
          List.find?_some (p := fun e : SeedPlacementCode => decide (e.position d = p)) hf
        exact ⟨e, List.mem_of_find?_eq_some hf, of_decide_eq_true hp⟩
  · rintro ⟨e, he, hep⟩
    cases hf : L.find? (fun e : SeedPlacementCode => decide (e.position d = p)) with
    | none =>
        have := (List.find?_eq_none.mp hf) e he
        exact absurd (decide_eq_true hep) this
    | some e' => simp

theorem support_cfg_eq (index : PlatformTileIndex platform) (L : List SeedPlacementCode) :
    (cfg index L).support = ↑((L.map fun e => e.position d).toFinset) := by
  ext p
  rw [mem_support_cfg, Finset.mem_coe, List.mem_toFinset, List.mem_map]

/-- A list of distinct positions with codes in an envelope is no longer than it. -/
theorem length_le_of_codes {E : List (List ℤ)} (h : List SeedPlacementCode)
    (hnd : (h.map fun e => e.position d).Nodup) (hE : ∀ c ∈ h, c.coords ∈ E) :
    h.length ≤ E.length := by
  have hcoords : (h.map SeedPlacementCode.coords).Nodup := by
    have : (h.map fun e => e.position d) =
        (h.map SeedPlacementCode.coords).map
          (fun l => (⟨l, 0⟩ : SeedPlacementCode).position d) := by
      rw [List.map_map]
      rfl
    rw [this] at hnd
    exact hnd.of_map _
  have hsub : (h.map SeedPlacementCode.coords).toFinset ⊆ E.toFinset := by
    intro l hl
    rw [List.mem_toFinset, List.mem_map] at hl
    obtain ⟨c, hc, rfl⟩ := hl
    exact List.mem_toFinset.mpr (hE c hc)
  calc h.length = (h.map SeedPlacementCode.coords).length := (List.length_map _).symm
    _ = (h.map SeedPlacementCode.coords).toFinset.card :=
        (List.toFinset_card_of_nodup hcoords).symm
    _ ≤ E.toFinset.card := Finset.card_le_card hsub
    _ ≤ E.length := List.toFinset_card_le _

variable {scale : ℕ+}
  {R : Blocks.Representation d t scale (TileType d (GluePort Label)) (TileType t (GluePort TL))}
  {slice : Blocks.SliceEmbedding t d}
  {Sim : System d Label} {T : System t TL}

section Main

variable (index : PlatformTileIndex platform)
  (hglue : Sim.glue = platform.glue) (htiles : Sim.tileSet = platform.tileSet)
  (htemp : Sim.temperature = 1)
  (root : List SeedPlacementCode) (hroot : Sim.seed = cfg index root)
  (hrootNodup : (root.map fun e => e.position d).Nodup)
  (hsim : Simulates R slice Sim T)
  (fibers : CanonicalFiberFamily R slice Sim T)
  (invariant : CanonicalReseedInvariant R slice Sim T fibers)
  (alpha : T.State) (halpha : T.Producible alpha)
  (E : List (List ℤ)) (hElen : ∀ l ∈ E, l.length = d)
  (hE : ∀ G : Sim.State, Sim.Producible G → R.represented slice G.1 = alpha.1 →
    ∀ p ∈ G.1.support, posCode p ∈ E)
  (accept : List SeedPlacementCode → Bool)
  (haccept : ∀ (L : List SeedPlacementCode) (G : Sim.State), G.1 = cfg index L →
    Sim.FiniteProduces Sim.seedState G →
      (accept L = true ↔ R.represented slice G.1 = alpha.1))

include hglue htiles htemp hroot hrootNodup hE haccept in
/-- Every finitely produced realization of `alpha` is the replay of a valid accepted
history inside the envelope, of length at most `|E|`. -/
theorem history_of_realization (H : Sim.State)
    (hH : Sim.FiniteProduces Sim.seedState H) (hrep : R.represented slice H.1 = alpha.1) :
    ∃ h : List SeedPlacementCode, valid index root h = true ∧ accept (root ++ h) = true ∧
      cfg index (root ++ h) = H.1 ∧
      (∀ c ∈ h, c.coords ∈ E ∧ c.tileId < index.tileCount) ∧ h.length ≤ E.length ∧
      ((root ++ h).map fun e => e.position d).Nodup := by
  obtain ⟨pls, run⟩ := System.PlacementRun.exists_of_finiteProduces Sim hH
  obtain ⟨h, -, hv, hcfg, hcodes⟩ :=
    valid_of_run Sim hglue htiles htemp index run root hroot
  have hHprod : Sim.Producible H := System.FiniteProduces.toProduces Sim hH
  have hmemE : ∀ c ∈ h, c.coords ∈ E ∧ c.tileId < index.tileCount := by
    intro c hc
    obtain ⟨⟨pl, hpl, hcp⟩, hlt⟩ := hcodes c hc
    refine ⟨?_, hlt⟩
    rw [hcp]
    apply hE H hHprod hrep
    rw [System.PlacementRun.support_eq Sim run]
    exact Or.inr ⟨pl, hpl, rfl⟩
  have hnd := (valid_invariant index h root hv).1 hrootNodup
  have hnd2 : (h.map fun e => e.position d).Nodup := by
    have hnd' := hnd
    rw [List.map_append] at hnd'
    exact (List.nodup_append.mp hnd').2.1
  have hlen : h.length ≤ E.length := length_le_of_codes h hnd2 (fun c hc => (hmemE c hc).1)
  refine ⟨h, hv, (haccept (root ++ h) H hcfg.symm hH).2 hrep, hcfg, hmemE, hlen, hnd⟩

include hglue htiles htemp hroot hrootNodup hsim fibers invariant halpha hE haccept in
/-- **The grown list decodes to a minimal realization carrying a canonical tail basis.** -/
theorem grow_correct :
    ∃ G : Sim.State, G.1 = cfg index (grow index root E accept E.length) ∧
      Sim.FiniteProduces Sim.seedState G ∧ R.represented slice G.1 = alpha.1 ∧
      Nonempty (CanonicalTailBasis R slice Sim T alpha G) ∧
      ((grow index root E accept E.length).map fun e => e.position d).Nodup ∧
      ∃ h : List SeedPlacementCode, grow index root E accept E.length = root ++ h ∧
        ∀ c ∈ h, c.coords.length = d ∧ c.tileId < index.tileCount := by
  -- A realization exists, and it is finitely produced inside the envelope.
  have hmemP : alpha.1 ∈ T.producibleAssemblies := ⟨alpha, halpha, rfl⟩
  rw [← hsim.equivalentProductions.producible_images] at hmemP
  obtain ⟨G₀, hG₀prod, hG₀rep⟩ := hmemP
  obtain ⟨fin, hfin, hfinSub, hagree⟩ := Sim.finite_window (envFinset d E) hG₀prod
  have hfinEq : fin = G₀ := by
    apply Subtype.ext
    apply hfinSub.antisymm
    intro p tile htile
    have hp : p ∈ G₀.1.support := by
      simp only [Configuration.mem_support, htile, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hagree p (mem_envFinset_of_posCode (hE G₀ hG₀prod hG₀rep p hp))]
    exact htile
  rw [hfinEq] at hfin
  obtain ⟨h₀, hv₀, ha₀, -, hE₀, hlen₀, -⟩ :=
    history_of_realization index hglue htiles htemp root hroot hrootNodup alpha E hE accept
      haccept G₀ hfin hG₀rep
  -- The least history.
  obtain ⟨h, hgrow, hv, ha, hmemE, hmin⟩ :=
    grow_spec index root E accept E.length h₀ hv₀ ha₀ hE₀ hlen₀
  have hst : Sim.seedState.1 = cfg index root := hroot
  obtain ⟨G, hrun, hGcfg⟩ := run_of_valid Sim hglue htiles htemp index h root Sim.seedState hst hv
  have hG : Sim.FiniteProduces Sim.seedState G := System.PlacementRun.toFiniteProduces Sim hrun
  have hGrep : R.represented slice G.1 = alpha.1 := (haccept (root ++ h) G hGcfg hG).1 ha
  have hnd := (valid_invariant index h root hv).1 hrootNodup
  have hGprod : Sim.Producible G := System.FiniteProduces.toProduces Sim hG
  -- The canonical tail basis at the minimal realization.
  let F : Finset (Position d) := ((root ++ h).map fun e => e.position d).toFinset
  have hsupport : G.1.support = ↑F := by
    rw [hGcfg, support_cfg_eq]
  have hFE : F ⊆ envFinset d E := by
    intro p hp
    have hpG : p ∈ G.1.support := by rw [hsupport]; exact hp
    exact mem_envFinset_of_posCode (hE G hGprod hGrep p hpG)
  have hcardF : F.card = root.length + h.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_append]
  have hmin' : ∀ (H : Sim.State) (K : Finset (Position d)),
      Sim.FiniteProduces Sim.seedState H → R.represented slice H.1 = alpha.1 →
      H.1.support = (K : Set (Position d)) → K ⊆ envFinset d E → F.card ≤ K.card := by
    intro H K hH hHrep hK hKE
    obtain ⟨h', hv', ha', hcfg', hmem', hlen', hnd'⟩ :=
      history_of_realization index hglue htiles htemp root hroot hrootNodup alpha E
        (fun G' hG' hrep' p hp => by
          exact hE G' hG' hrep' p hp) accept haccept H hH hHrep
    have hle := hmin h' hv' ha' hmem' hlen'
    have hKeq : K = ((root ++ h').map fun e => e.position d).toFinset := by
      apply Finset.coe_injective
      rw [← hK, ← hcfg', support_cfg_eq]
    rw [hcardF, hKeq, List.toFinset_card_of_nodup hnd', List.length_map, List.length_append]
    omega
  refine ⟨G, by rw [hgrow]; exact hGcfg, hG, hGrep,
    ⟨CanonicalMinimalSeed.tailBasis fibers invariant halpha hG hGrep (envFinset d E) F hsupport
      hFE hmin'⟩, by rw [hgrow]; exact hnd, h, hgrow, ?_⟩
  intro c hc
  obtain ⟨hlenc, hltc⟩ := (valid_invariant index h root hv).2 c hc
  exact ⟨hlenc, hltc⟩

end Main

/-- A program's initialized system is the simulator reseeded at a state with the
program's decoded seed. -/
theorem program_system_eq (index : PlatformTileIndex platform)
    (hglue : Sim.glue = platform.glue) (htiles : Sim.tileSet = platform.tileSet)
    (htemp : Sim.temperature = 1) (program : ProgramData)
    (hv : program.SeedValid index 1) (G : Sim.State)
    (hG : G.1 = program.decodeSeed index) (hf : G.1.support.Finite) :
    program.system index 1 Nat.one_pos hv = Sim.reseed G hf := by
  simp only [ProgramData.system, System.reseed, System.mk.injEq]
  exact ⟨hglue.symm, htiles.symm, hG.symm, htemp.symm⟩

/-- **Correctness of the grown program.** -/
theorem grow_simulates (index : PlatformTileIndex platform)
    (hglue : Sim.glue = platform.glue) (htiles : Sim.tileSet = platform.tileSet)
    (htemp : Sim.temperature = 1)
    (root : List SeedPlacementCode) (hroot : Sim.seed = cfg index root)
    (hrootNodup : (root.map fun e => e.position d).Nodup)
    (hrootValid : ∀ e ∈ root, e.coords.length = d ∧ e.tileId < index.tileCount)
    (hsim : Simulates R slice Sim T)
    (fibers : CanonicalFiberFamily R slice Sim T)
    (invariant : CanonicalReseedInvariant R slice Sim T fibers)
    (alpha : T.State) (halpha : T.Producible alpha) (halphaFinite : alpha.1.support.Finite)
    (E : List (List ℤ))
    (hE : ∀ G : Sim.State, Sim.Producible G → R.represented slice G.1 = alpha.1 →
      ∀ p ∈ G.1.support, posCode p ∈ E)
    (accept : List SeedPlacementCode → Bool)
    (haccept : ∀ (L : List SeedPlacementCode) (G : Sim.State), G.1 = cfg index L →
      Sim.FiniteProduces Sim.seedState G →
        (accept L = true ↔ R.represented slice G.1 = alpha.1))
    (program : ProgramData) (hseed : program.seed = grow index root E accept E.length) :
    ∃ hv : program.SeedValid index 1,
      Simulates R slice (program.system index 1 Nat.one_pos hv) (T.reseed alpha halphaFinite) := by
  obtain ⟨G, hGcfg, -, -, ⟨basis⟩, hnd, h, hgrow, hh⟩ :=
    grow_correct index hglue htiles htemp root hroot hrootNodup hsim fibers invariant alpha
      halpha E hE accept haccept
  have hdec : program.decodeSeed index = G.1 := by
    rw [decodeSeed_eq_cfg, hseed, hGcfg]
  have hmem : ∀ e ∈ program.seed, e.coords.length = d ∧ e.tileId < index.tileCount := by
    intro e he
    rw [hseed, hgrow, List.mem_append] at he
    rcases he with he | he
    · exact hrootValid e he
    · exact hh e he
  have hv : program.SeedValid index 1 :=
    { coords_length := fun e he => (hmem e he).1
      tileId_lt := fun e he => (hmem e he).2
      positions_nodup := by rw [hseed]; exact hnd
      isAssembly := by rw [hdec]; exact G.2.2.1
      stable := by
        rw [hdec]
        have hs := G.2.2.2
        rw [htemp, hglue] at hs
        exact hs }
  refine ⟨hv, ?_⟩
  have hsimR := CanonicalTailBasis.Simulates.reseed_of_canonicalTail hsim basis halphaFinite
  rw [program_system_eq index hglue htiles htemp program hv G hdec.symm
    (basis.source_finite hsim halphaFinite)]
  exact hsimR

end

end FiniteSeedGrow

end Simulation

end Tile



end

-- source: Tile.Construction.Seed.CarriedWordSelectionPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CarriedWordSelectionPrimrec

open Tile.Geometry Tile.Simulation Tile.ATAM

open Tile.Construction.Encoding.SideEncoder (Mark tileAt markAt Binds LaterBinds)

open Tile.Construction.Select.CarriedWordSelection (codeTab segDir side4)

open Tile.Simulation.BoundedLengthSearch (anyBelow anyBelow_iff)

variable (code : CanonicalTargetCode 2)

theorem bond_facePort (tile tile' : TileCode) (e e' : Direction 2) :
    code.gluePhysics.bond (code.facePort tile e) (code.facePort tile' e') =
      rawBond code (rawPort code tile (directionIndex e))
        (rawPort code tile' (directionIndex e')) := by
  unfold CanonicalTargetCode.facePort rawPort
  cases h1 : tile.faces.getD (directionIndex e) none with
  | none => simp [rawBond]
  | some g =>
      cases h2 : tile'.faces.getD (directionIndex e') none with
      | none =>
          by_cases hg : g < code.glueStrengths.length
          · simp [rawBond, hg, GluePhysics.bond]
          · simp [rawBond, hg]
      | some g' =>
          by_cases hg : g < code.glueStrengths.length
          · by_cases hg' : g' < code.glueStrengths.length
            · simp only [hg, hg', dif_pos, Option.bind_some, if_true, rawBond]
              by_cases hgg : g = g'
              · subst hgg
                simp [GluePhysics.bond, CanonicalTargetCode.gluePhysics,
                  List.getElem?_eq_getElem hg]
              · have hne : (⟨g, hg⟩ : Fin code.glueStrengths.length) ≠ ⟨g', hg'⟩ := by
                  intro h; exact hgg (congrArg Fin.val h)
                simp [GluePhysics.bond, hne, hgg]
            · simp [rawBond, hg, hg', GluePhysics.bond]
          · simp [rawBond, hg]

variable (hcode : code.Valid)

theorem binds_iff_raw (j i : Fin code.tiles.length) (s : Fin 4) :
    Binds code hcode (tileAt code j) (segDir s) (tileAt code i) ↔
      bindsRaw code j s i = true := by
  unfold Binds bindsRaw
  have hb : bondStrength (code.system hcode).glue.interactionLaw (tileAt code i)
      (tileAt code j) (segDir s) =
      code.gluePhysics.bond (code.facePort (code.tiles[(i : ℕ)]'i.isLt) (segDir s))
        (code.facePort (code.tiles[(j : ℕ)]'j.isLt) (segDir s).opposite) := rfl
  rw [hb, bond_facePort, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
  unfold dirIn dirOut
  simp [Nat.pos_iff_ne_zero]

theorem later_iff_raw (j i : Fin code.tiles.length) (s : Fin 4) :
    LaterBinds code hcode (tileAt code j) (segDir s) i ↔
      laterRaw code j s i = true := by
  unfold LaterBinds laterRaw
  rw [anyBelow_iff]
  constructor
  · rintro ⟨k, hik, hk⟩
    exact ⟨k, k.isLt, by simp [hik, (binds_iff_raw code hcode j k s).1 hk]⟩
  · rintro ⟨k, hk, hP⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    exact ⟨⟨k, hk⟩, hP.1, (binds_iff_raw code hcode j ⟨k, hk⟩ s).2 hP.2⟩

theorem markAt_eq_raw (j i : Fin code.tiles.length) (s : Fin 4) :
    markAt code hcode (tileAt code j) (segDir s) i = markRaw code j s i := by
  unfold markAt markRaw
  by_cases hb : Binds code hcode (tileAt code j) (segDir s) (tileAt code i)
  · rw [if_pos hb, (binds_iff_raw code hcode j i s).1 hb, cond_true]
    by_cases hl : LaterBinds code hcode (tileAt code j) (segDir s) i
    · rw [if_pos hl, (later_iff_raw code hcode j i s).1 hl, cond_true]
    · have hf : laterRaw code j s i = false := by
        cases h : laterRaw code j s i
        · rfl
        · exact absurd ((later_iff_raw code hcode j i s).2 h) hl
      rw [if_neg hl, hf, cond_false]
  · have hf : bindsRaw code j s i = false := by
      cases h : bindsRaw code j s i
      · rfl
      · exact absurd ((binds_iff_raw code hcode j i s).2 h) hb
    rw [if_neg hb, hf, cond_false]

/-- **The flag table is its raw restatement.** -/
theorem codeTab_eq_raw (r : ℕ) (s : Fin 4) : codeTab code hcode r s = codeTabRaw code r s := by
  unfold codeTab codeTabRaw
  by_cases h : 1 ≤ r ∧ r - 1 < code.tiles.length
  · rw [dif_pos h, if_pos h]
    have hside : Tile.Construction.Encoding.TileSetEncoder.sideOf code hcode ⟨r - 1, h.2⟩
        (side4 (s + 2)) =
        Tile.Construction.Encoding.SideEncoder.sideString code hcode (tileAt code ⟨r - 1, h.2⟩)
            (segDir s) := by
      unfold Tile.Construction.Encoding.TileSetEncoder.sideOf
      rw [Tile.Construction.Encoding.TileSetEncoder.encT_getElem,
          Tile.Construction.Encoding.TileSetEncoder.record_sides]
      rfl
    rw [hside]
    unfold Tile.Construction.Encoding.SideEncoder.sideString
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro m h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Function.comp_apply]
      have hm : m < code.tiles.length := by simpa using h2
      exact markAt_eq_raw code hcode ⟨r - 1, h.2⟩ ⟨m, hm⟩ s
  · rw [dif_neg h, if_neg h]

end Tile.Construction.Seed.CarriedWordSelectionPrimrec



end

-- source: Tile.Simulation.ProgramRowsAdequate
section

namespace Tile

namespace Simulation

open ATAM

universe v

namespace ProgramData

variable {d targetDim : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- The table decode of any content is the semantic decode of its
normalization. -/
theorem decodeBlock_eq_of_rows (program : ProgramData)
    (index : PlatformTileIndex platform) (code : CanonicalTargetCode targetDim)
    (row : ℕ → Option ℕ)
    (hdecoder : program.decoder = rowsOf index program.scale row)
    (R : Blocks.Representation d targetDim program.scale
      (TileType d (GluePort Label)) (TileType targetDim (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content d program.scale (TileType d (GluePort Label)),
      UsesOnly platform.tileSet B →
        decodeOutput code (row (index.blockRank program.scale B)) = R.decode B)
    (B : Blocks.Content d program.scale (TileType d (GluePort Label))) :
    program.decodeBlock index code B = R.decode (normalize index program.scale B) := by
  rw [← decodeBlock_normalize program index code B,
    decodeBlock_of_rowsOf program index code row hdecoder]
  exact hagree _ (normalize_usesOnly index program.scale B)

/-- Decoder validity of a generated table. -/
theorem decoderValid_of_rows (program : ProgramData)
    (index : PlatformTileIndex platform) (code : CanonicalTargetCode targetDim)
    (row : ℕ → Option ℕ)
    (hdecoder : program.decoder = rowsOf index program.scale row)
    (hout : ∀ rank targetId, row rank = some targetId →
      targetId < code.tiles.length)
    (R : Blocks.Representation d targetDim program.scale
      (TileType d (GluePort Label)) (TileType targetDim (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content d program.scale (TileType d (GluePort Label)),
      UsesOnly platform.tileSet B →
        decodeOutput code (row (index.blockRank program.scale B)) = R.decode B) :
    program.DecoderValid index code where
  length_eq := by rw [hdecoder, rowsOf_length]
  output_lt := by
    intro output houtput targetId heq
    rw [hdecoder] at houtput
    obtain ⟨rank, _, hrow⟩ := mem_rowsOf index program.scale row houtput
    exact hout rank targetId (hrow.trans heq)
  mono := by
    intro small large hsub tile hsmall
    rw [decodeBlock_eq_of_rows program index code row hdecoder R hagree] at hsmall ⊢
    exact R.valid (normalize_mono index program.scale hsub) hsmall

/-- **Adequacy of a generated table program.** -/
theorem programAdequate_of_rows (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature) (slice : Blocks.SliceEmbedding targetDim d)
    (code : CanonicalTargetCode targetDim) (hcode : code.Valid)
    (row : ℕ → Option ℕ) {s : ℕ+} (hs : program.scale = s)
    (hdecoder : program.decoder = rowsOf index s row)
    (hout : ∀ rank targetId, row rank = some targetId →
      targetId < code.tiles.length)
    (R : Blocks.Representation d targetDim s
      (TileType d (GluePort Label)) (TileType targetDim (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content d s (TileType d (GluePort Label)),
      UsesOnly platform.tileSet B →
        decodeOutput code (row (index.blockRank s B)) = R.decode B)
    (hseedValid : program.SeedValid index temperature)
    (hsim : Simulates R slice
      (program.system index temperature htemperature hseedValid) (code.system hcode)) :
    ProgramAdequate platform index temperature htemperature slice code hcode program := by
  subst hs
  have hvalid := decoderValid_of_rows program index code row hdecoder hout R hagree
  refine ⟨hseedValid, hvalid, ?_⟩
  apply simulates_congr_on_usesOnly _ hsim
  intro B hB
  change program.decodeBlock index code B = R.decode B
  rw [decodeBlock_eq_of_rows program index code row hdecoder R hagree B,
    normalize_eq index program.scale B hB]

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Simulation.BlockEnvelope
section

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace BlockEnvelope

open ATAM Geometry SeedListReplay FiniteSeedGrow

universe v

noncomputable section

theorem posOf_posCode {d : ℕ} (p : Position d) : posOf d (posCode p) = p :=
  position_posCode p 0

theorem posCode_vec3 (a b c : ℤ) : posCode (![a, b, c] : Position 3) = [a, b, c] := by
  simp [posCode, List.ofFn_succ]

theorem posCode_vec2 (a b : ℤ) : posCode (![a, b] : Position 2) = [a, b] := by
  simp [posCode, List.ofFn_succ]

theorem posCode_injective {d : ℕ} : Function.Injective (posCode (d := d)) := by
  intro p q h
  exact List.ofFn_injective h

theorem posCode_posOf2 (c : List ℤ) : posCode (posOf 2 c) = code2 c := by
  have h : posOf 2 c = ![c.getD 0 0, c.getD 1 0] := by
    funext i
    fin_cases i <;> rfl
  rw [h, posCode_vec2]
  rfl

theorem posCode_origin : posCode (Position.origin : Position 3) = [0, 0, 0] := by
  have h : (Position.origin : Position 3) = ![0, 0, 0] := by
    funext i
    fin_cases i <;> rfl
  rw [h, posCode_vec3]

variable (slice : Blocks.SliceEmbedding 2 3)
  (hslice : ∀ q : Position 2, slice.embed q = ![q 0, q 1, 0])

include hslice in
theorem posCode_embed (c : List ℤ) : posCode (slice.embed (posOf 2 c)) = embedC c := by
  rw [hslice, posCode_vec3]
  rfl

theorem posCode_translate (B : Position 3) (e : Direction 3) :
    posCode (Position.translate e.step B) = shiftC (posCode B) e := by
  unfold shiftC posCode
  congr 1
  funext i
  rw [getD_ofFn]
  rfl

theorem cellC_eq (s : ℕ+) (b : List ℤ) (r : Blocks.Offset 3 s) :
    cellC s b (finFunctionFinEquiv r) = posCode (Blocks.cellOf s (posOf 3 b) r) := by
  unfold cellC posCode
  congr 1
  funext i
  have h := BoundedLengthSearch.seqAt_finFunctionFinEquiv r i
  unfold BoundedLengthSearch.seqAt at h
  rw [h]
  rfl

theorem mem_env {s : ℕ+} {seed : List (PositionCode × ℕ)} {b : List ℤ}
    (hb : b ∈ blocksC seed) (r : Blocks.Offset 3 s) :
    posCode (Blocks.cellOf s (posOf 3 b) r) ∈ envC s seed := by
  unfold envC
  rw [List.mem_flatMap]
  refine ⟨b, hb, List.mem_map.mpr ⟨finFunctionFinEquiv r, ?_, cellC_eq s b r⟩⟩
  exact List.mem_range.mpr (finFunctionFinEquiv r).2

theorem env_block {s : ℕ+} {seed : List (PositionCode × ℕ)} {x : List ℤ}
    (hx : x ∈ envC s seed) :
    ∃ b ∈ blocksC seed, ∃ r : Blocks.Offset 3 s, x = posCode (Blocks.cellOf s (posOf 3 b) r) := by
  unfold envC at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨b, hb, hk⟩ := hx
  obtain ⟨k, hkr, rfl⟩ := List.mem_map.mp hk
  have hlt : k < (s : ℕ) ^ 3 := List.mem_range.mp hkr
  refine ⟨b, hb, finFunctionFinEquiv.symm ⟨k, hlt⟩, ?_⟩
  rw [← cellC_eq, Equiv.apply_symm_apply]

include hslice in
/-- **Every cell of a clean realization of the target seed lies in the envelope.** -/
theorem support_mem_env {X : Type*} (s : ℕ+) (code : CanonicalTargetCode 2)
    (R : Blocks.Representation 3 2 s X (TileType 2 (GluePort code.Label)))
    (C : Configuration (Position 3) X) (hclean : R.MapsCleanly slice C)
    (hrep : R.represented slice C = code.decodeSeed) (p : Position 3)
    (hp : p ∈ C.support) : posCode p ∈ envC s code.seed := by
  have hocc : Blocks.OccupiedBlock s C (Blocks.blockIndex s p) := by
    refine ⟨Blocks.offset s p, ?_⟩
    show C (Blocks.cellOf s (Blocks.blockIndex s p) (Blocks.offset s p)) ≠ none
    rw [Blocks.cellOf_address]
    exact hp
  have hc : Blocks.MapsCleanlyTo s slice C code.decodeSeed := by
    have h := hclean
    unfold Blocks.Representation.MapsCleanly at h
    rwa [hrep] at h
  have hblock : posCode (Blocks.blockIndex s p) ∈ blocksC code.seed := by
    rcases hc with horig | hnear
    · rw [horig _ hocc, posCode_origin]
      exact List.mem_cons_self ..
    · obtain ⟨q, hq, hw⟩ := hnear _ hocc
      obtain ⟨tile, htile⟩ := Option.ne_none_iff_exists'.mp hq
      obtain ⟨e, he, rfl, -⟩ := CanonicalTargetCode.decodeSeed_eq_some htile
      have hemb : posCode (slice.embed (e.1.decode 2)) = embedC e.1.coords :=
        posCode_embed slice hslice e.1.coords
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr ⟨e, he, ?_⟩
      rcases hw with heq | hadj
      · rw [heq, hemb]
        exact List.mem_cons_self ..
      · obtain ⟨dir, hdir⟩ := hadj.symm
        rw [hdir, posCode_translate, hemb]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨dir, mem_dirs dir, rfl⟩)
  have hcell := mem_env (s := s) hblock (Blocks.offset s p)
  rwa [posOf_posCode, Blocks.cellOf_address] at hcell

variable {Label : Type v} [DecidableEq Label] {platform : TilePlatform 3 Label}

theorem rankUpTo_eq_sum (index : PlatformTileIndex platform) (m : ℕ)
    (L : List SeedPlacementCode) (b : List ℤ) (M : ℕ) :
    rankUpTo index m L b M = ∑ k ∈ Finset.range M,
      symL index L (cellC m b k) * (index.tileCount + 1) ^ k := by
  induction M with
  | zero => rfl
  | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl

theorem symL_posCode (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (p : Position 3) :
    symL index L (posCode p) = (index.symbolOf (cfg index L p)).val := by
  have h := cfg_position index L ⟨posCode p, 0⟩
  rw [position_posCode] at h
  rw [h, symL, symF, Option.map_map]
  rfl

theorem rankL_eq (index : PlatformTileIndex platform) (s : ℕ+) (L : List SeedPlacementCode)
    (B : Position 3) :
    rankL index s L (posCode B) = index.blockRank s (Blocks.extract s (cfg index L) B) := by
  unfold rankL
  rw [rankUpTo_eq_sum, PlatformTileIndex.blockRank, finFunctionFinEquiv_apply,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun cell _ => ?_
  congr 1
  have hc := cellC_eq s (posCode B) (finFunctionFinEquiv.symm cell)
  rw [Equiv.apply_symm_apply, posOf_posCode] at hc
  rw [hc, symL_posCode]
  rfl

theorem blockRank_empty (index : PlatformTileIndex platform) (s : ℕ+) :
    index.blockRank s (fun _ => none) = 0 := by
  rw [PlatformTileIndex.blockRank, finFunctionFinEquiv_apply]
  simp [PlatformTileIndex.symbolOf]

theorem decodeSeed_posOf (code : CanonicalTargetCode 2) (q : List ℤ) :
    code.decodeSeed (posOf 2 q) = (seedIdAt code q).map code.tileOfId := by
  unfold CanonicalTargetCode.decodeSeed seedIdAt
  have hp : (fun e : PositionCode × ℕ => decide (e.1.decode 2 = posOf 2 q)) =
      fun e => samePos 2 ⟨e.1.coords, 0⟩ ⟨q, 0⟩ := by
    funext e
    rw [Bool.eq_iff_iff, decide_eq_true_iff, samePos_iff]
    rfl
  rw [hp]
  cases code.seed.find? (fun e => samePos 2 ⟨e.1.coords, 0⟩ ⟨q, 0⟩) <;> rfl

theorem decodeOutput_eq_iff (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (x y : Option ℕ) (hx : ∀ i, x = some i → i < code.tiles.length)
    (hy : ∀ i, y = some i → i < code.tiles.length) :
    ProgramData.decodeOutput code x = y.map code.tileOfId ↔ x = y := by
  have htile : ∀ i (h : i < code.tiles.length),
      code.tileOfId i = code.decodeTile (code.tiles[i]'h) := by
    intro i h
    unfold CanonicalTargetCode.tileOfId
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  cases x with
  | none =>
      cases y with
      | none => simp [ProgramData.decodeOutput]
      | some j => simp [ProgramData.decodeOutput]
  | some i =>
      have hi := hx i rfl
      cases y with
      | none => simp [ProgramData.decodeOutput, hi]
      | some j =>
          have hj := hy j rfl
          simp only [ProgramData.decodeOutput, hi, dite_true, Option.map_some,
            Option.some.injEq, htile j hj]
          have hnd := hcode.tiles_nodup
          constructor
          · intro h
            have h' : (code.tiles.map code.decodeTile)[i]'(by simpa using hi) =
                (code.tiles.map code.decodeTile)[j]'(by simpa using hj) := by
              simpa using h
            exact (hnd.getElem_inj_iff).mp h'
          · rintro rfl
            rfl

include hslice in
theorem represented_posOf (index : PlatformTileIndex platform) (s : ℕ+)
    (code : CanonicalTargetCode 2) (row : ℕ → Option ℕ)
    (R : Blocks.Representation 3 2 s (TileType 3 (GluePort Label))
      (TileType 2 (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content 3 s (TileType 3 (GluePort Label)),
      UsesOnly platform.tileSet B →
        R.decode B = ProgramData.decodeOutput code (row (index.blockRank s B)))
    (L : List SeedPlacementCode) (huses : UsesOnly platform.tileSet (cfg index L))
    (q : List ℤ) :
    R.represented slice (cfg index L) (posOf 2 q) =
      ProgramData.decodeOutput code (row (rankL index s L (embedC q))) := by
  rw [Blocks.Representation.represented_apply,
    hagree (Blocks.extract s (cfg index L) (slice.embed (posOf 2 q))) (fun r t h => huses _ t h),
    ← posCode_embed slice hslice q, rankL_eq]

include hslice in
/-- **The test recognizes realizations of the target seed.** -/
theorem accept_iff (index : PlatformTileIndex platform) (s : ℕ+)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (row : ℕ → Option ℕ)
    (R : Blocks.Representation 3 2 s (TileType 3 (GluePort Label))
      (TileType 2 (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content 3 s (TileType 3 (GluePort Label)),
      UsesOnly platform.tileSet B →
        R.decode B = ProgramData.decodeOutput code (row (index.blockRank s B)))
    (hrow0 : row 0 = none) (hrowlt : ∀ r i, row r = some i → i < code.tiles.length)
    (L : List SeedPlacementCode) (huses : UsesOnly platform.tileSet (cfg index L))
    (hclean : R.MapsCleanly slice (cfg index L)) :
    accept index s row code L = true ↔ R.represented slice (cfg index L) = code.decodeSeed := by
  have hseedlt : ∀ q i, seedIdAt code q = some i → i < code.tiles.length := by
    intro q i h
    unfold seedIdAt at h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hcode.tileId_lt e (List.mem_of_find?_eq_some he)
  have hpoint : ∀ q : List ℤ, row (rankL index s L (embedC q)) = seedIdAt code q ↔
      R.represented slice (cfg index L) (posOf 2 q) = code.decodeSeed (posOf 2 q) := by
    intro q
    rw [represented_posOf slice hslice index s code row R hagree L huses q, decodeSeed_posOf,
      decodeOutput_eq_iff code hcode _ _ (hrowlt _) (hseedlt q)]
  unfold accept
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨hQ, hL⟩
    funext q2
    by_cases hq : posCode q2 ∈ targetsC code.seed
    · have h := (hpoint (posCode q2)).1 (hQ _ hq)
      rwa [show posOf 2 (posCode q2) = q2 from position_posCode q2 0] at h
    · have hnone : code.decodeSeed q2 = none := by
        by_contra hne
        obtain ⟨tile, htile⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨e, he, rfl, -⟩ := CanonicalTargetCode.decodeSeed_eq_some htile
        apply hq
        unfold targetsC
        refine List.mem_map.mpr ⟨embedC e.1.coords, ?_, ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, List.mem_cons_self ..⟩)
        · rw [show posCode (e.1.decode 2) = code2 e.1.coords from posCode_posOf2 e.1.coords]
          rfl
      rw [hnone]
      have hempty : Blocks.extract s (cfg index L) (slice.embed q2) = fun _ => none := by
        funext r
        by_contra hne
        apply hq
        have hp : Blocks.cellOf s (slice.embed q2) r ∈ (cfg index L).support := hne
        obtain ⟨e, he, hep⟩ := (mem_support_cfg index L _).1 hp
        obtain ⟨x, hx, hxe⟩ := hL e he
        obtain ⟨b, hb, r', hb'⟩ := env_block hx
        have hpos : posCode (Blocks.cellOf s (slice.embed q2) r) =
            List.ofFn fun i : Fin 3 => e.coords.getD i 0 := by
          rw [← hep]
          rfl
        rw [← hxe, hb'] at hpos
        have hcell := posCode_injective hpos
        have hblk := congrArg (Blocks.blockIndex s) hcell
        rw [Blocks.blockIndex_cellOf, Blocks.blockIndex_cellOf, hslice] at hblk
        unfold targetsC
        refine List.mem_map.mpr ⟨b, hb, ?_⟩
        have h0 := congrFun hblk 0
        have h1 := congrFun hblk 1
        rw [show posCode q2 = [q2 0, q2 1] by
          rw [show q2 = ![q2 0, q2 1] by funext i; fin_cases i <;> rfl, posCode_vec2]; rfl]
        unfold code2
        have h0' : q2 0 = b.getD 0 0 := h0
        have h1' : q2 1 = b.getD 1 0 := h1
        rw [h0', h1']
      rw [Blocks.Representation.represented_apply, hempty,
        hagree (fun _ => none) (fun _ _ h => by simp at h), blockRank_empty, hrow0]
      rfl
  · intro hrep
    refine ⟨fun q _ => (hpoint q).2 (by rw [hrep]), fun e he => ?_⟩
    have hp : e.position 3 ∈ (cfg index L).support :=
      (mem_support_cfg index L _).2 ⟨e, he, rfl⟩
    exact ⟨_, support_mem_env slice hslice s code R _ hclean hrep _ hp, rfl⟩

end

end BlockEnvelope

end Simulation

end Tile



end

-- source: Tile.Construction.Platform.ExecutableScale
section

set_option autoImplicit false

namespace Tile.Construction.Platform.ExecutableScale

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Model.Scale.maxCounter

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch

attribute [local irreducible] Tile.Construction.Model.Scale.scaleR5

theorem scalePred_spec (code : CanonicalTargetCode 2) :
    scalePred code + 1 =
      (Tile.Construction.Model.Repr.blockScale code.tiles.length : ℕ) := by
  change Tile.Construction.Model.Scale.scaleR5 code.tiles.length - 1 + 1 =
    Tile.Construction.Model.Scale.scaleR5 code.tiles.length
  have h := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).2.1
  omega

end Tile.Construction.Platform.ExecutableScale



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Seed.MacroSeedLane
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedLane

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Seed.Columns (Entry Templates seedManifest mem_seedManifest cellPos)

open Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY lanePath trunk seedRel)

open Tile.Construction.Seed.LaneVacant (resCol resEnd ResCell NeighbourResidue)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz vec)

open Tile.Construction.Model.ServiceInstallLayout (rotSide)

open Tile.Construction.Model.Scale (Pt)

theorem laneY_eq (n : ℕ) : laneY n = Tile.Construction.Model.Repr.halfScale n + 58 := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  have ha : (Tile.Construction.Model.Scale.radiusR5 n : ℤ) = 17 *
      Tile.Construction.Chain.RetentionHome.hz n + 57 := by
    have := (Tile.Construction.Model.Scale.scaleR5_closed_form n).1
    unfold Tile.Construction.Chain.RetentionHome.hz; omega
  unfold laneY; omega

theorem laneX_eq (n : ℕ) : laneX n = -(32 * Lz n) - 58 := by
  unfold laneX Lz; ring

theorem half_ge (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n :=
  Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

variable {SL : Type} [DecidableEq SL]

open Tile.Construction.Model.ServiceInstallLayout (slice Payload)

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane

open Tile.Construction.Model.Witness (R5CodeData)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedLane



end

-- source: Tile.Construction.Seed.MacroSeedValid
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedValid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed Tile.Simulation

open Tile.Construction.Seed.Columns (Entry physics dirOf dirIndex opp dx dy dz decodePort seedManifest mem_seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile Reach)

open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin laneY_eq laneX_eq half_ge Lz_nonneg)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM r5SeedList r5Program posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_checks branchTemplates_bounds headEntry)

open Tile.Construction.Chain.RetentionHome (Lz)

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2

theorem centreRel_eq : centreRel = pos 0 0 (-14) := by
  funext i; fin_cases i <;> rfl

theorem rho_eq (k : Fin 4) (p : Position 3) : rho k p = (qt k).rotatePosition p := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem rho_zero (p : Position 3) : rho 0 p = p := by
  funext i; fin_cases i <;> rfl

theorem rho_injective (k : Fin 4) : Function.Injective (rho k) := by
  intro p q h
  rw [rho_eq, rho_eq] at h
  exact (qt k).rotatePosition_injective h

theorem placeR5_eq_translate (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    placeR5 n y₀ r = Position.translate (vOff n y₀) r := by
  funext i
  simp only [vOff, placeR5, Position.translate_apply, Pi.zero_apply, add_zero]
  ring

theorem placeR5_injective (n : ℕ) (y₀ : Position 2) : Function.Injective (placeR5 n y₀) := by
  intro p q h
  rw [placeR5_eq_translate, placeR5_eq_translate] at h
  exact add_left_cancel h

theorem move_eq (n : ℕ) (y₀ : Position 2) (k : Fin 4) (p : Position 3) :
    move (qt k) (vOff n y₀) p = placeR5 n y₀ (rho k p) := by
  rw [placeR5_eq_translate, rho_eq]; rfl

theorem move_zero_eq (n : ℕ) (y₀ : Position 2) (p : Position 3) :
    move .zero (vOff n y₀) p = placeR5 n y₀ p := by
  rw [show QuarterTurn.zero = qt 0 from rfl, move_eq, rho_zero]

theorem centreM_pos (mask : Fin 4 → Bool) :
    (centreM mask).map SeedCell.position = centreRel :: trunk := by
  simp only [centreM, List.map_cons, List.map_map]; rfl

theorem laneM_pos (n : ℕ) : (laneM n).map SeedCell.position = lanePath n := by
  simp only [laneM, lanePath, List.map_append, List.map_map]; rfl

theorem pieceM_pos (n : ℕ) (w : List Bool) :
    (pieceM n w).map SeedCell.position = lanePath n ++ resPos n w := by
  simp only [pieceM, List.map_append, laneM_pos]

theorem movedM_pos {α β : Type} [DecidableEq α] [DecidableEq β] (k : QuarterTurn)
    (v : Position 3) (f : α → β) (M : Manifest 3 α) :
    (movedM k v f M).map SeedCell.position = (M.map SeedCell.position).map (move k v) := by
  simp only [movedM, List.map_map]; rfl

theorem mem_lanePath {n : ℕ} {q : Position 3} (hq : q ∈ lanePath n) :
    (∃ j : ℕ, (j : ℤ) < laneY n ∧ q = pos 0 ((j : ℤ) + 1) (-32)) ∨
    (∃ j : ℕ, (j : ℤ) < -laneX n ∧ q = pos (-((j : ℤ) + 1)) (laneY n) (-32)) ∨
    (∃ j : ℕ, j < 38 ∧ q = pos (laneX n) (laneY n) (-31 + (j : ℤ))) := by
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inr ⟨j, List.mem_range.mp hj, rfl⟩)

theorem res_coords {n : ℕ} {w : List Bool} {q : Position 3} (hq : q ∈ resPos n w) :
    ∃ i < w.length, ∃ e ∈ colTemplate branchTemplates w i,
      q 0 = -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) ∧
        q 1 = Tile.Construction.Model.Repr.halfScale n + 97 + e.y ∧ q 2 = e.z := by
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  refine ⟨i, hi, e, he, ?_, ?_, ?_⟩ <;>
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]

theorem laneY_pos (n : ℕ) : 58 ≤ laneY n := by
  have := half_ge n; have := Lz_nonneg n; rw [laneY_eq]; omega

theorem laneX_neg (n : ℕ) : laneX n ≤ -58 := by
  have := Lz_nonneg n; rw [laneX_eq]; omega

/-- **The side-`S` cells lie in the quadrant `x ≤ 0 < y`.** -/
theorem side0 (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ lanePath n ++ resPos n w) : q 0 ≤ 0 ∧ 1 ≤ q 1 := by
  have hY := laneY_pos n
  have hX := laneX_neg n
  rcases List.mem_append.mp hq with hq | hq
  · rcases mem_lanePath hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      simp [Tile.Construction.Seed.MacroSeedCensus.pos] <;> omega
  · obtain ⟨i, hi, e, he, h0, h1, -⟩ := res_coords hq
    have hb := branchTemplates_bounds _ _ _ e he
    have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
    have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
    have hw := half_ge n
    have hL := Lz_nonneg n
    rw [h0, h1]
    omega

theorem lanePath_nodup (n : ℕ) : (lanePath n).Nodup := by
  unfold lanePath
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).1; omega
  · rintro a ha b hb rfl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    have := (pos_inj h).1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rintro a ha b hb rfl
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha <;>
      have := (pos_inj h).2.2 <;> omega

/-- **The side-`S` positions are distinct**: lane segments, the residue columns, and the
riser against the residue (they meet in `(x, y)` only at the head, at `z = 7`). -/
theorem side_nodup (n : ℕ) (w : List Bool) :
    (lanePath n ++ resPos n w).Nodup := by
  rw [List.nodup_append]
  refine ⟨lanePath_nodup n,
    Tile.Construction.Seed.Columns.seedManifest_position_nodup branchTemplates_checks (resOrigin n)
        w, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨i, hi, e, he, h0, h1, h2⟩ := res_coords hb
  have hbd := branchTemplates_bounds _ _ _ e he
  rcases mem_lanePath ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h0 h1 h2
    rw [laneX_eq] at h0
    rw [laneY_eq] at h1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hx : e.x = -41 := by push_cast at h0; omega
      have hy : e.y = -39 := by omega
      have hhe := hbd.2.2.2.2.2.2.2 hx hy
      subst hhe
      simp [headEntry] at h2
      omega
    · have hlo := Tile.Construction.Seed.Columns.colTemplate_lo branchTemplates_checks w
        (by omega : i ≠ 0) e he
      have : (32 : ℤ) * i ≥ 32 := by exact_mod_cast (by omega : 32 * i ≥ 32)
      omega

theorem quad_rho (k : Fin 4) {q : Position 3} (h0 : q 0 ≤ 0) (h1 : 1 ≤ q 1) :
    Quad k (rho k q) := by
  fin_cases k <;> simp [Quad, rho] <;> omega

theorem quad_disj {k k' : Fin 4} (h : k ≠ k') {p : Position 3} (hk : Quad k p)
    (hk' : Quad k' p) : False := by
  fin_cases k <;> fin_cases k' <;> simp [Quad] at h hk hk' <;> omega

theorem quad_axis {k : Fin 4} {p : Position 3} (hk : Quad k p) (h0 : p 0 = 0) (h1 : p 1 = 0) :
    False := by
  fin_cases k <;> simp [Quad] at hk <;> omega

theorem seedRelM_eq (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) :
    seedRelM n words mask = trunk ++ sides n words mask := rfl

theorem mem_sides {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) {r : Position 3}
    (hr : r ∈ sides n words mask) : ∃ k, mask k = true ∧ Quad k r := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
  by_cases hm : mask k = true
  · rw [if_pos hm] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h0, h1⟩ := side0 n (hlen k) hq
    exact ⟨k, hm, quad_rho k h0 h1⟩
  · rw [if_neg hm] at hk; simp at hk

theorem trunk_axis {r : Position 3} (hr : r ∈ trunk) : r 0 = 0 ∧ r 1 = 0 ∧ r 2 ≤ -15 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
  simp [Tile.Construction.Seed.MacroSeedCensus.pos]

/-- **The signed-frame cells are distinct**, for every `n`, mask and words of length `L`. -/
theorem rel_nodup (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (centreRel :: seedRelM n words mask).Nodup := by
  rw [seedRelM_eq, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · have := (trunk_axis h).2.2; rw [centreRel_eq] at this; simp at this
    · obtain ⟨k, -, hk⟩ := mem_sides hlen h
      rw [centreRel_eq] at hk
      exact quad_axis hk (by simp) (by simp)
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · split
      · exact (side_nodup n (words k)).map (rho_injective k)
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 4)
      intro k k' _ _ hkk
      simp only [Function.onFun]
      intro p hp hp'
      have hsplit : ∀ k'' : Fin 4, p ∈ (if mask k'' then (lanePath n ++ resPos n (words k'')).map
          (rho k'') else []) → Quad k'' p := by
        intro k'' h
        by_cases hm : mask k'' = true
        · rw [if_pos hm] at h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          obtain ⟨h0, h1⟩ := side0 n (hlen k'') hq
          exact quad_rho k'' h0 h1
        · rw [if_neg hm] at h; simp at h
      exact quad_disj hkk (hsplit k hp) (hsplit k' hp')
  · intro a ha b hb hab
    subst hab
    obtain ⟨h0, h1, -⟩ := trunk_axis ha
    obtain ⟨k, -, hk⟩ := mem_sides hlen hb
    exact quad_axis hk h0 h1

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)

include hC

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)

include hP

end Piece

section Platform

variable {L : Type} [DecidableEq L]

variable (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
  (words : Fin 4 → List Bool)

/-- **The emitted positions are the placed `SEEDC` and `seedRelM` cells**, in order. -/
theorem fullM_pos :
    (fullM ι n y₀ mask words).map SeedCell.position =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
  rw [seedRelM_eq, ← List.cons_append, fullM, List.map_append, List.map_append, movedM_pos,
    centreM_pos, List.map_flatMap, List.map_flatMap]
  congr 1
  · exact List.map_congr_left (fun p _ => move_zero_eq n y₀ p)
  · congr 1
    funext k
    by_cases hm : mask k = true
    · rw [if_pos hm, if_pos hm, movedM_pos, pieceM_pos, List.map_map]
      exact List.map_congr_left (fun p _ => move_eq n y₀ k p)
    · rw [if_neg hm, if_neg hm]; rfl

variable {ι n y₀ mask words}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)

include hlen

theorem fullM_nodup : ((fullM ι n y₀ mask words).map SeedCell.position).Nodup := by
  rw [fullM_pos]
  exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)

end Platform

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

end Hub

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))

include hlen hglue

end Connect

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

theorem r5ValidProgram_seed (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).seed =
      (centreRel :: seedRelM n words mask).map
        (fun r => (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
          SeedPlacementCode)) := by
  simp only [r5ValidProgram, r5Program, r5SeedList, List.map_cons]

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)

include hlen hstockC hstockS

end Program

end Tile.Construction.Seed.MacroSeedValid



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

/-- Numeric ids are supplied by the repaired platform's actual index. -/
theorem program_eq :
    (codeData code hcode hseed scalePred decoder).program =
      let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
      Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
        (input.mask hcode) (input.words hcode) := rfl

/-- The installed emitted program is valid at temperature one. -/
theorem seed_valid :
    (codeData code hcode hseed scalePred decoder).program.SeedValid
        Tile.Construction.Platform.Platform.tileIndex 1 :=
  (codeData code hcode hseed scalePred decoder).seedValid

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Native.ExecutableDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableDecoder

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Simulation.BoundedLengthSearch (firstBelow firstBelow_spec)

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem centreBit_iff (τ : TileType 3 (GluePort String)) :
    centreBit τ = true ↔ τ = Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre := by
  unfold centreBit
  exact decide_eq_true_iff

theorem takeVec_getD (τ : TileType 3 (GluePort String)) (d : Fin 4) (k : ℕ) :
    (takeVec τ).getD d.val false = true ↔
      Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k
          τ := by
  classical
  have h : (takeVec τ).getD d.val false =
      decide (Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) 0 τ) := by
    fin_cases d <;> rfl
  rw [h, decide_eq_true_iff]
  exact Iff.rfl

theorem passVec_getD (τ : TileType 3 (GluePort String)) (d : Fin 4) (k : ℕ) :
    (passVec τ).getD d.val false = true ↔
      Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
          (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ := by
  classical
  have h : (passVec τ).getD d.val false =
      decide (Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
          (Tile.Construction.Seed.MacroSeedLane.sideIdx d) 0 τ) := by
    fin_cases d <;> rfl
  rw [h, decide_eq_true_iff]
  exact Iff.rfl

theorem allBelow_iff (P : ℕ → Bool) (k : ℕ) :
    allBelow P k = true ↔ ∀ j < k, P j = true := by
  unfold allBelow
  have : ∀ l : List ℕ, l.foldr (fun j acc => P j && acc) true = true ↔
      ∀ j ∈ l, P j = true := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [this]
  simp

theorem option_eq_of_some_iff {α : Type*} {x y : Option α}
    (h : ∀ a, x = some a ↔ y = some a) : x = y := by
  cases x with
  | none =>
      cases y with
      | none => rfl
      | some b => exact absurd ((h b).2 rfl) (by simp)
  | some a => exact ((h a).1 rfl).symm

theorem decodeOutput_some_of_lt (code : CanonicalTargetCode 2) {i : ℕ}
    (hi : i < code.tiles.length) :
    ProgramData.decodeOutput code (some i) = some (code.tileOfId i) := by
  simp [ProgramData.decodeOutput, hi, CanonicalTargetCode.tileOfId,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem cand_eq (code : CanonicalTargetCode 2) (d : Fin 4) {k : ℕ}
    (hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length) :
    Tile.Construction.Select.Sites.cand code code.tiles.length d k =
      ProgramData.decodeOutput code (some (k % code.tiles.length)) := by
  have hpos : 0 < code.tiles.length := by
    unfold Tile.Construction.Select.Sites.siteCount at hk
    rcases Nat.eq_zero_or_pos code.tiles.length with h | h
    · rw [h] at hk; simp at hk
    · exact h
  have hlt : k % code.tiles.length < code.tiles.length := Nat.mod_lt _ hpos
  rw [decodeOutput_some_of_lt code hlt]
  simp [Tile.Construction.Select.Sites.cand, hk, CanonicalTargetCode.tileOfId,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

theorem seedId_eq (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) :
    seedId code = (code.seed[0]'(by omega)).2 := by
  unfold seedId
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < code.seed.length)]
  rfl

section Agreement

variable (code : CanonicalTargetCode 2)
  (B : Blocks.Content 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)
    (TileType 3 (GluePort String)))
  (hB : UsesOnly Tile.Construction.Platform.Platform.platform.tileSet B)

include hB in
/-- A runtime reader at a cell of the block's rank reads the cell's tile. -/
theorem read_cell {β : Type*} (default : β) (f : TileType 3 (GluePort String) → β)
    (o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)) :
    index.readSymbol default f
        (index.symbolAt (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length)
            B)
          (cellIndex o)) =
      Option.casesOn (motive := fun _ => β) (B o) default f := by
  unfold cellIndex
  rw [PlatformTileIndex.symbolAt_blockRank]
  cases hcell : B o with
  | none => exact index.readSymbol_symbolOf_none default f
  | some τ => exact index.readSymbol_symbolOf_of_mem default f (hB o τ hcell)

include hB in
/-- Commitment of a site on the runtime side equals the layout's commit
predicate. -/
theorem commitB_iff (d : Fin 4) (k : ℕ)
    (hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length) :
    commitB code.tiles.length d
        (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B) k = true ↔
      (∃ τ, B (Tile.Construction.Select.Sites.station code.tiles.length d k) = some τ ∧
          Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k
              τ) ∧
        ∀ j < k, ∃ τ, B (Tile.Construction.Select.Sites.station code.tiles.length d j) = some τ ∧
          Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
              (Tile.Construction.Seed.MacroSeedLane.sideIdx d) j τ := by
  have hst : ∀ j, j < Tile.Construction.Select.Sites.siteCount code.tiles.length →
      stationIdx code.tiles.length d j =
        cellIndex (Tile.Construction.Select.Sites.station code.tiles.length d j) := by
    intro j hj
    unfold stationIdx
    rw [dif_pos ⟨d.isLt, hj⟩]
  unfold commitB takeAt passAt
  simp only [Bool.and_eq_true, allBelow_iff]
  rw [hst k hk, read_cell code B hB]
  apply and_congr
  · cases hcell : B (Tile.Construction.Select.Sites.station code.tiles.length d k) with
    | none => simp
    | some τ =>
        change (takeVec τ).getD d.val false = true ↔ _
        rw [takeVec_getD τ d k]
        simp
  · apply forall_congr'
    intro j
    apply imp_congr_right
    intro hj
    rw [hst j (by omega), read_cell code B hB]
    cases hcell : B (Tile.Construction.Select.Sites.station code.tiles.length d j) with
    | none => simp
    | some τ =>
        change (passVec τ).getD d.val false = true ↔ _
        rw [passVec_getD τ d j]
        simp

include hB in
/-- **Agreement.**  On every block content that uses only the platform, the
executable rank decoder followed by the program's output reading is the
installed R5Star decode. -/
theorem decodeRank_native (hcode : code.Valid) (hseed : code.seed.length = 1) :
    ProgramData.decodeOutput code
        (row code (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B)) =
      (Tile.Construction.Tower.History.representation code hcode hseed).decode B := by
  have hrep : (Tile.Construction.Tower.History.representation code hcode hseed).decode B =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode B := by
    simp only [Tile.Construction.Tower.History.representation,
        Tile.Construction.Platform.Construction.representation_eq,
      Tile.Construction.Native.CommitDecoder.CommitLayout.toRepresentation]
  have hLc : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center =
      Tile.Construction.Model.Repr.centerOff code.tiles.length := by
    rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hLseed : ∀ τ, (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf
      τ =
      Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed τ := by
    intro τ; rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hLside : ∀ τ, (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).sideOf
      τ =
      Tile.Construction.Native.CommonDecoder.sideOf τ := by
    intro τ; rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hLcommit : ∀ d k, (Tile.Construction.Platform.Construction.layout code hcode hseed 0
      []).Commit d k B ↔
      k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
        ((∃ τ, B (Tile.Construction.Select.Sites.station code.tiles.length d k) = some τ ∧
            Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d)
                k τ) ∧
          ∀ j < k, ∃ τ, B (Tile.Construction.Select.Sites.station code.tiles.length d j) = some τ ∧
            Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
                (Tile.Construction.Seed.MacroSeedLane.sideIdx d) j τ) := by
    intro d k; rw [Tile.Construction.Platform.Construction.layout_eq_positional]; exact Iff.rfl
  have hLentry : ∀ d k, (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry
      d k B =
      Tile.Construction.Select.Sites.cand code code.tiles.length d k := by
    intro d k; rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hseedlt : (code.seed[0]'(by omega)).2 < code.tiles.length :=
    hcode.tileId_lt _ (List.mem_iff_getElem.mpr ⟨0, by omega, rfl⟩)
  have hc := read_cell code B hB false centreBit (Tile.Construction.Model.Repr.centerOff
      code.tiles.length)
  have hs := read_cell code B hB none sideCode (Tile.Construction.Model.Repr.centerOff
      code.tiles.length)
  have hrow : row code (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      B) =
      bif Option.casesOn (motive := fun _ => Bool) (B (Tile.Construction.Model.Repr.centerOff
          code.tiles.length))
          false centreBit then some (seedId code) else
        Option.casesOn (motive := fun _ => Option ℕ)
          (Option.casesOn (motive := fun _ => Option ℕ)
            (B (Tile.Construction.Model.Repr.centerOff code.tiles.length)) none sideCode) none
          fun d => (firstBelow (commitB code.tiles.length d
              (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B))
            (Tile.Construction.Select.Sites.siteCount code.tiles.length)).map
                (· % code.tiles.length) := by
    unfold row decodeRank centreAt sideAt centreIdx
    rw [hc, hs]
  rw [hrep, hrow]
  generalize Tile.Construction.Platform.Construction.layout code hcode hseed 0 [] =
      L at hLc hLseed hLside hLcommit hLentry ⊢
  apply option_eq_of_some_iff
  intro t
  rw [CommitLayout.decode_eq_some_iff, hLc]
  cases hcentre : B (Tile.Construction.Model.Repr.centerOff code.tiles.length) with
  | none => simp [ProgramData.decodeOutput]
  | some τ =>
    simp only [Option.some.injEq, exists_eq_left', hLseed, hLside]
    by_cases hcen : τ = Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre
    · have hbit : centreBit τ = true := (centreBit_iff τ).2 hcen
      have hsrc : Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed τ =
          some (code.tileOfId (code.seed[0]'(by omega)).2) := by
        unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf
        rw [if_pos hcen]
      simp only [hbit, cond_true]
      rw [seedId_eq code hseed, decodeOutput_some_of_lt code hseedlt, hsrc]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨h, _⟩)
        · exact h
        · exact absurd h (by simp)
    · have hbit : centreBit τ = false := by
        cases h : centreBit τ
        · rfl
        · exact absurd ((centreBit_iff τ).1 h) hcen
      have hnone : Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed τ =
          none := by
        unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf
        rw [if_neg hcen]
      simp only [hbit, cond_false]
      rw [hnone]
      simp only [reduceCtorEq, false_or]
      simp only [true_and]
      unfold sideCode
      cases hside : Tile.Construction.Native.CommonDecoder.sideOf τ with
      | none => simp [ProgramData.decodeOutput]
      | some d =>
        simp only [Option.map_some, Option.some.injEq, exists_eq_left', hLcommit, hLentry]
        have hspec := firstBelow_spec
          (commitB code.tiles.length d.val
            (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B))
          (Tile.Construction.Select.Sites.siteCount code.tiles.length)
        constructor
        · intro hout
          cases hfirst : firstBelow (commitB code.tiles.length d.val
              (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B))
              (Tile.Construction.Select.Sites.siteCount code.tiles.length) with
          | none =>
              rw [hfirst] at hout
              exact absurd hout (by simp [ProgramData.decodeOutput])
          | some k =>
              obtain ⟨hk, hb, _⟩ := (hspec.2 k).1 hfirst
              rw [hfirst] at hout
              change ProgramData.decodeOutput code (some (k % code.tiles.length)) = some t
                at hout
              refine ⟨d, k, rfl, ⟨hk, (commitB_iff code B hB d k hk).1 hb⟩, ?_⟩
              rw [cand_eq code d hk]
              exact hout
        · rintro ⟨d', k, hdd, ⟨hk, htake, hpass⟩, hcand⟩
          rw [← hdd] at htake hpass hcand
          have hkb := (commitB_iff code B hB d k hk).2 ⟨htake, hpass⟩
          have hkL : L.Commit d k B := (hLcommit d k).2 ⟨hk, htake, hpass⟩
          have hfirst : firstBelow (commitB code.tiles.length d.val
              (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B))
              (Tile.Construction.Select.Sites.siteCount code.tiles.length) = some k := by
            refine (hspec.2 k).2 ⟨hk, hkb, fun j hj => ?_⟩
            cases hjb : commitB code.tiles.length d.val
                (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B) j
                    with
            | false => rfl
            | true =>
                have hjL : L.Commit d j B := (hLcommit d j).2
                  ⟨by omega, (commitB_iff code B hB d j (by omega)).1 hjb⟩
                have := CommitLayout.commit_exclusive L hjL hkL
                omega
          rw [hfirst]
          change ProgramData.decodeOutput code (some (k % code.tiles.length)) = some t
          rw [← cand_eq code d hk]
          exact hcand

end Agreement

end

end Tile.Construction.Native.ExecutableDecoder



end

-- source: Tile.Construction.Seed.WordsPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Seed.WordsPrimrec

open Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Seed.CarriedWordSelectionPrimrec

open Tile.Construction.Seed.CarriedWordPrimrec

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.Construction.Select.SiteIndex (bits)

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Model.Scale.scaleR5

theorem seedContent_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) :
    seedContent code hcode n = seedContentRaw code n := by
  unfold seedContent Tile.Construction.Select.CarriedWordSelection.codeContent seedContentRaw
  congr 1
  funext r s
  exact codeTab_eq_raw code hcode r s

theorem seedWord_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid) (n r : ℕ)
    (d : Fin 4) : seedWord code hcode n r d = seedWordRaw code n r d := by
  unfold seedWord seedWordRaw
  rw [seedContent_eq_raw]

theorem tileId_eq (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) :
    (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).tileId =
        headTileId code := by
  unfold headTileId Tile.Construction.Seed.CodeBuilderSeedInput.Input.tileId
  rw [(Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).seed_eq]
  rfl

theorem words_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode =
        wordsRaw code := by
  funext k
  unfold Tile.Construction.Seed.CodeBuilderSeedInput.Input.words
      Tile.Construction.Seed.Input.r5SeedWords wordsRaw
  rw [tileId_eq, seedWord_eq_raw]

theorem mask_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode =
        maskRaw code := by
  funext k
  unfold Tile.Construction.Seed.CodeBuilderSeedInput.Input.mask Tile.Construction.Seed.Input.r5Mask
      maskRaw
  rw [tileId_eq, codeTab_eq_raw]

end Tile.Construction.Seed.WordsPrimrec



end

-- source: Tile.Construction.Native.SeedRaw
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedRaw

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile)

open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex

theorem centreM_eq (mask : Fin 4 → Bool) :
    centreM mask = (centreK mask).map fun c => (⟨toPos c.1, c.2.tile⟩ : SeedCell 3 ℕ) := by
  unfold centreM centreK
  simp only [List.map_cons, List.map_map]
  first
    | rfl
    | (congr 1
       all_goals first
         | rfl
         | (congr 1; funext i; fin_cases i <;> rfl)
         | (apply List.map_congr_left; intro j _; rfl))

theorem laneM_eq (n : ℕ) :
    laneM n = (laneK n).map fun c => (⟨toPos c.1, c.2.tile⟩ : SeedCell 3 ℕ) := by
  unfold laneM laneK
  simp only [List.map_append, List.map_map]
  rfl

theorem resM_eq (n : ℕ) (w : List Bool) :
    resM n w = (resK n w).map fun c => (⟨toPos c.1, c.2.tile⟩ : SeedCell 3 ℕ) := by
  unfold resK
  simp only [resM, seedManifest, Tile.Construction.Seed.Columns.column, List.map_flatMap,
      List.map_map]
  apply List.flatMap_congr
  intro i _
  apply List.map_congr_left
  intro e _
  simp only [colCell, Function.comp_apply]
  congr 1
  funext a
  fin_cases a <;>
    simp [cellPos, toPos, resOriginT, resOrigin, Tile.Construction.Seed.MacroSeedCensus.pos,
      Tile.Construction.Seed.Columns.pos, Tile.Construction.Chain.RetentionHome.Lz] <;> ring

theorem pieceM_eq (n : ℕ) (w : List Bool) :
    pieceM n w = (pieceK n w).map fun c => (⟨toPos c.1, c.2.tile⟩ : SeedCell 3 ℕ) := by
  unfold pieceM pieceK
  rw [laneM_eq, resM_eq, List.map_append]

theorem placeR5_rho (n : ℕ) (y₀ : Position 2) (k : Fin 4) (t : ℤ × ℤ × ℤ) :
    placeR5 n y₀ (rho k (toPos t)) = toPos (placeT n (y₀ 0) (y₀ 1) (rhoT k t)) := by
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [placeR5, rho, rhoT, placeT, toPos, Position.translate, Blocks.origin,
      Blocks.scaleInt, Tile.Construction.Model.Repr.frameShift,
          Tile.Construction.Model.Repr.blockScale, Tile.Construction.Seed.MacroSeedCensus.pos,
      Tile.Construction.Encoding.GridLayout.slice, Blocks.SliceEmbedding.plane2In3,
          Tile.Construction.Race.Generated.pos,
      PNat.mk_coe] <;> ring

/-- **The emitted manifest is the keyed manifest.** -/
theorem fullM_eq_keyed (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
    (words : Fin 4 → List Bool) :
    fullM Tile.Construction.Seed.Inventory.runtimeLabel n y₀ mask words =
      (keyedRel n mask words).map fun c =>
        (⟨toPos (placeT n (y₀ 0) (y₀ 1) (rhoT c.2.1 c.1)), keyTile c.2.1 c.2.2⟩ :
          SeedCell 3 String) := by
  unfold fullM keyedRel
  rw [List.map_append, List.map_map, List.map_flatMap]
  congr 1
  · unfold movedM
    rw [centreM_eq, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, moveCell]
    rw [move_zero_eq, ← placeR5_rho, rho_zero]
    rfl
  · congr 1
    funext k
    by_cases hm : mask k = true
    · rw [if_pos hm, if_pos hm, List.map_map]
      unfold movedM
      rw [pieceM_eq, List.map_map]
      apply List.map_congr_left
      intro c _
      simp only [Function.comp_apply, moveCell]
      rw [move_eq, ← placeR5_rho]
      rfl
    · rw [if_neg hm, if_neg hm]
      rfl

/-- **The emitted seed list is the keyed list.** -/
theorem seed_eq_keyed (scalePred : ℕ) (decoder : List (Option ℕ)) (n : ℕ)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (Tile.Construction.Seed.Seed.program scalePred decoder n y₀ mask words).seed =
      (keyedRel n mask words).map (placement n (y₀ 0) (y₀ 1)) := by
  have hseed := r5ValidProgram_seed (index := Tile.Construction.Platform.Platform.tileIndex)
    (ι := Tile.Construction.Seed.Inventory.runtimeLabel) (n := n) (y₀ := y₀) (mask := mask)
        (words := words)
    scalePred decoder
  change (r5ValidProgram scalePred decoder Tile.Construction.Platform.Platform.tileIndex
    Tile.Construction.Seed.Inventory.runtimeLabel n y₀ mask words).seed = _
  rw [hseed]
  have hpos := fullM_pos Tile.Construction.Seed.Inventory.runtimeLabel n y₀ mask words
  have hnodup := fullM_nodup (ι := Tile.Construction.Seed.Inventory.runtimeLabel) (y₀ := y₀)
      (mask := mask) hlen
  set M := fullM Tile.Construction.Seed.Inventory.runtimeLabel n y₀ mask words with hM
  have hstep : (centreRel :: seedRelM n words mask).map (fun r =>
      (⟨posCode (placeR5 n y₀ r), r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel
        n y₀ mask words r⟩ : SeedPlacementCode)) =
      M.map (fun c => (⟨posCode c.position, tidOf Tile.Construction.Platform.Platform.tileIndex
                          (M.raw c.position)⟩ :
        SeedPlacementCode)) := by
    have hcomp : (fun c : SeedCell 3 String => (⟨posCode c.position,
        tidOf Tile.Construction.Platform.Platform.tileIndex (M.raw c.position)⟩ :
            SeedPlacementCode)) =
        (fun p => (⟨posCode p, tidOf Tile.Construction.Platform.Platform.tileIndex (M.raw p)⟩ :
                    SeedPlacementCode)) ∘
          SeedCell.position := by
      funext c
      simp only [Function.comp_apply]
    rw [hcomp, ← List.map_map, hpos, List.map_map]
    rfl
  rw [hstep]
  have hraw : M.map (fun c => (⟨posCode c.position,
      tidOf Tile.Construction.Platform.Platform.tileIndex (M.raw c.position)⟩ :
          SeedPlacementCode)) =
      M.map (fun c => (⟨posCode c.position,
        tidOf Tile.Construction.Platform.Platform.tileIndex (some c.tile)⟩ :
            SeedPlacementCode)) := by
    apply List.map_congr_left
    intro c hc
    rw [Manifest.raw_apply_of_mem_of_position_nodup hc hnodup]
  rw [hraw, hM, fullM_eq_keyed, List.map_map]
  rfl

theorem branch_mem_allEntries {b f l : Bool} {e : Entry} (he : e ∈ branchTemplates b f l) :
    e ∈ allEntries := by
  unfold allEntries
  apply List.mem_append_right
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨b, by cases b <;> simp, f, by cases f <;> simp, l, by cases l <;> simp, he⟩

theorem keyedRel_mem (n : ℕ) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (c : (ℤ × ℤ × ℤ) × Fin 4 × Entry) (hc : c ∈ keyedRel n mask words) :
    c.2.2 ∈ allEntries := by
  have hfix : ∀ e ∈ [seedcE, trunkE, northE, turnE, westE, cornerE, riserE], e ∈ allEntries :=
    fun e he => List.mem_append_left _ (List.mem_append_left _ he)
  have hhub : ∀ m, hubE m ∈ allEntries := fun m =>
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨m, Finset.mem_toList.mpr (Finset.mem_univ m), rfl⟩))
  have hpiece : ∀ w, ∀ c ∈ pieceK n w, c.2 ∈ allEntries := by
    intro w c hc
    unfold pieceK laneK resK at hc
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hc
    rcases hc with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨i, _, e, he, rfl⟩
    · unfold northT; split <;> exact hfix _ (by simp)
    · unfold westT; split <;> exact hfix _ (by simp)
    · exact hfix _ (by simp)
    · exact branch_mem_allEntries he
  unfold keyedRel at hc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with ⟨d, hd, rfl⟩ | ⟨k, _, hk⟩
  · unfold centreK at hd
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
    rcases hd with rfl | ⟨j, _, rfl⟩
    · exact hfix _ (by simp)
    · unfold trunkT; split
      · exact hhub mask
      · exact hfix _ (by simp)
  · split at hk
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
      exact hpiece _ d hd
    · simp at hk

theorem idLookup_eq (k : Fin 4) {e : Entry} (he : e ∈ allEntries) : idLookup k e = idFun k e := by
  unfold idLookup
  have hlt : allEntries.idxOf e < allEntries.length := List.idxOf_lt_length_iff.mpr he
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]

open Tile.Construction.Seed.WordsPrimrec

/-- **The installed native seed is the raw seed.** -/
theorem program_seed_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (Tile.Construction.Platform.Construction.codeData code hcode hseed scalePred
        decoder).program.seed =
      nativeSeedRaw code := by
  rw [Tile.Construction.Platform.Construction.program_eq]
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  have hentry : code.seed.headD (⟨[]⟩, 0) = input.entry := by
    rw [input.seed_eq]; rfl
  show (Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
    (input.mask hcode) (input.words hcode)).seed = _
  rw [seed_eq_keyed scalePred decoder code.tiles.length input.origin _ _
    (input.words_length hcode), mask_eq_raw code hcode hseed, words_eq_raw code hcode hseed]
  unfold nativeSeedRaw headCoords
  rw [hentry]
  apply List.map_congr_left
  intro c hc
  unfold placement placementL
  rw [idLookup_eq _ (keyedRel_mem _ _ _ c hc)]
  rfl

end Tile.Construction.Native.SeedRaw



end

-- source: Tile.Construction.Platform.CanonicalCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Platform.CanonicalCertificate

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

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] assembled

/-- The hereditary interval invariant for this certificate's own fibers. -/
theorem reseedInvariant
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    CanonicalReseedInvariant
      (Tile.Construction.Tower.History.representation code hcode hseed)
          Tile.Construction.Encoding.GridLayout.slice
      (Tile.Construction.Tower.History.simulator code hcode hseed) (code.system hcode)
      (certificate code hcode h1 hseed).fibers :=
  (assembled code hcode h1 hseed).2

end

end Tile.Construction.Platform.CanonicalCertificate



end

-- source: Tile.Construction.Native.ProgramSerialization
section

set_option autoImplicit false

namespace Tile.Construction.Native.ProgramSerialization

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Simulation.CanonicalSingletonRoot

open Tile.Construction.Native.ExecutableDecoder (row decodeRank commitB centreAt sideAt centreIdx seedId index)

open Tile.Simulation.BoundedLengthSearch (firstBelow firstBelow_spec)

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Every output of the rank decoder is the seed id or below the tile count. -/
theorem decodeRank_out (n s r i : ℕ) (h : decodeRank n s r = some i) : i = s ∨ i < n := by
  unfold decodeRank at h
  cases hc : centreAt (index.symbolAt r (centreIdx n)) with
  | true =>
      simp only [hc, cond_true, Option.some.injEq] at h
      exact Or.inl h.symm
  | false =>
      right
      cases hs : sideAt (index.symbolAt r (centreIdx n)) with
      | none => simp [hc, hs] at h
      | some d =>
          simp only [hc, hs, cond_false] at h
          cases hf : firstBelow (commitB n d r) (Tile.Construction.Select.Sites.siteCount n) with
          | none => simp [hf] at h
          | some k =>
              simp only [hf, Option.map_some, Option.some.injEq] at h
              obtain ⟨hk, _, _⟩ := ((firstBelow_spec _ _).2 k).1 hf
              have hpos : 0 < n := by
                unfold Tile.Construction.Select.Sites.siteCount at hk
                rcases Nat.eq_zero_or_pos n with h0 | h0
                · rw [h0] at hk; simp at hk
                · exact h0
              rw [← h]
              exact Nat.mod_lt _ hpos

/-- Row outputs of a valid rooted code are in range. -/
theorem row_rootCode_lt (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (rank i : ℕ)
    (h : row (rootCode code) rank = some i) : i < code.tiles.length := by
  have hseedlt : seedId (rootCode code) < code.tiles.length :=
    (rootCode_valid code hcode h1).tileId_lt (rootEntry code) (List.mem_singleton_self _)
  rcases decodeRank_out _ _ _ _ h with h' | h'
  · rw [h']; exact hseedlt
  · exact h'

/-- Initialized systems depend only on the serialized seed list. -/
theorem system_eq_of_seed_eq {p q : ProgramData} (temperature : ℕ)
    (htemperature : 0 < temperature)
    (hp : p.SeedValid Tile.Construction.Platform.Platform.tileIndex temperature)
    (hq : q.SeedValid Tile.Construction.Platform.Platform.tileIndex temperature)
        (h : p.seed = q.seed) :
    p.system Tile.Construction.Platform.Platform.tileIndex temperature htemperature hp =
      q.system Tile.Construction.Platform.Platform.tileIndex temperature htemperature hq := by
  cases p
  cases q
  simp only at h
  subst h
  rfl

/-- The scale of a program with the native scale predecessor. -/
theorem scale_eq (code : CanonicalTargetCode 2) (p : ProgramData)
    (hscale : p.scalePred = Tile.Construction.Platform.ExecutableScale.scalePred code) :
    p.scale = Tile.Construction.Model.Repr.blockScale code.tiles.length :=
  PNat.eq (by rw [ProgramData.scale_val, hscale]; exact
                  Tile.Construction.Platform.ExecutableScale.scalePred_spec code)

/-- **Adequacy from one rooted simulation.**  A program with the native scale
and the rooted decoder table is adequate for a valid temperature-one target as
soon as the rooted installed decoder simulates the target from the program's
own initialized system. -/
theorem adequate_of_rooted (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (p : ProgramData)
    (hscale : p.scalePred = Tile.Construction.Platform.ExecutableScale.scalePred code)
    (hdecoder : p.decoder = decoderRows (rootCode code))
    (hseedValid : p.SeedValid Tile.Construction.Platform.Platform.tileIndex 1)
    (hsim : Simulates
      (Tile.Construction.Tower.History.representation (rootCode code) (rootCode_valid code hcode h1)
        (rootCode_singleton code))
      Tile.Construction.Encoding.GridLayout.slice
      (p.system Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos hseedValid)
          (code.system hcode)) :
    ProgramAdequate Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice code hcode p := by
  have hs : p.scale = Tile.Construction.Model.Repr.blockScale (rootCode code).tiles.length :=
      scale_eq code p hscale
  have hrows : p.decoder = ProgramData.rowsOf Tile.Construction.Platform.Platform.tileIndex
      (Tile.Construction.Model.Repr.blockScale (rootCode code).tiles.length)
          (row (rootCode code)) := hdecoder
  exact ProgramData.programAdequate_of_rows p Tile.Construction.Platform.Platform.tileIndex 1
      Nat.one_pos
    Tile.Construction.Encoding.GridLayout.slice code hcode (row (rootCode code)) hs
    hrows (row_rootCode_lt code hcode h1)
    (Tile.Construction.Tower.History.representation (rootCode code) (rootCode_valid code hcode h1)
      (rootCode_singleton code))
    (fun B hB => Tile.Construction.Native.ExecutableDecoder.decodeRank_native (rootCode code) B hB
      (rootCode_valid code hcode h1) (rootCode_singleton code))
    hseedValid hsim

end

end Tile.Construction.Native.ProgramSerialization



end

-- source: Tile.Construction.Native.ExecutableCompiler
section

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Simulation.CanonicalSingletonRoot

open Tile.Simulation.SeedListReplay Tile.Simulation.SeedListSearch

open Tile.Simulation.BlockEnvelope Tile.Simulation.FiniteSeedGrow

open Tile.Construction.Native.ProgramSerialization (decoderRows adequate_of_rooted row_rootCode_lt)

open Tile.Construction.Native.SeedRaw (nativeSeedRaw)

open Tile.Construction.Native.SingletonCompiler (compileSingleton)

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The rank decoder reads nothing from the empty block. -/
theorem row_zero (code : CanonicalTargetCode 2) : Tile.Construction.Native.ExecutableDecoder.row
    code 0 = none := by
  unfold Tile.Construction.Native.ExecutableDecoder.row
      Tile.Construction.Native.ExecutableDecoder.decodeRank
    Tile.Construction.Native.ExecutableDecoder.centreAt
        Tile.Construction.Native.ExecutableDecoder.sideAt
  simp [PlatformTileIndex.symbolAt]

theorem slice_embed (q : Position 2) : Tile.Construction.Encoding.GridLayout.slice.embed q =
    ![q 0, q 1, 0] := rfl

/-- **Adequacy of the emitted program for every valid temperature-one target.** -/
theorem compile_correct_proof (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) :
    ProgramAdequate Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice code hcode (compile code) := by
  have hv' : (rootCode code).Valid := rootCode_valid code hcode h1
  have hs' : (rootCode code).seed.length = 1 := rootCode_singleton code
  have h1' : (rootCode code).temperature = 1 := h1
  -- The rooted installed simulator and its native seed list.
  have hseedEq : (Tile.Construction.Platform.Construction.codeData (rootCode code) hv' hs' 0
      []).program.seed =
      (compileSingleton (rootCode code)).seed :=
    Tile.Construction.Native.SeedRaw.program_seed_eq_raw (rootCode code) hv' hs' 0 []
  have hvalid0 : (compileSingleton (rootCode code)).SeedValid
      Tile.Construction.Platform.Platform.tileIndex 1 :=
    ProgramData.SeedValid.transport Tile.Construction.Platform.Platform.tileIndex
      (Tile.Construction.Platform.Construction.seed_valid (rootCode code) hv' hs' 0 []) hseedEq
      (ProgramData.decodeSeed_eq_of_seed_eq Tile.Construction.Platform.Platform.tileIndex hseedEq)
  have hsys : (compileSingleton (rootCode code)).system
      Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      hvalid0 = Tile.Construction.Tower.History.simulator (rootCode code) hv' hs' :=
    Tile.Construction.Native.ProgramSerialization.system_eq_of_seed_eq 1 Nat.one_pos hvalid0
      (Tile.Construction.Platform.Construction.seed_valid (rootCode code) hv' hs' 0 []) hseedEq.symm
  have hglue : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').glue =
      Tile.Construction.Platform.Platform.platform.glue := by rw [← hsys]; rfl
  have htiles : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').tileSet =
      Tile.Construction.Platform.Platform.platform.tileSet := by rw [← hsys]; rfl
  have htemp : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').temperature =
      1 := by
    rw [← hsys]; rfl
  have hroot : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').seed =
      cfg Tile.Construction.Platform.Platform.tileIndex (nativeSeedRaw (rootCode code)) := by
          rw [← hsys]; rfl
  have hrootNodup : ((nativeSeedRaw (rootCode code)).map fun e => e.position 3).Nodup :=
    hvalid0.positions_nodup
  have hrootValid : ∀ e ∈ nativeSeedRaw (rootCode code),
      e.coords.length = 3 ∧ e.tileId < Tile.Construction.Platform.Platform.tileIndex.tileCount :=
    fun e he => ⟨hvalid0.coords_length e he, hvalid0.tileId_lt e he⟩
  -- The canonical certificate of the rooted simulation.
  have hsim := (Tile.Construction.Platform.CanonicalCertificate.certificate (rootCode code) hv' h1'
      hs').simulates
  -- The original seed as a state reachable from the root.
  obtain ⟨a, ha1, hafp, hf, hres⟩ := rootCode_recovery code hcode h1
  have halpha := ATAM.System.FiniteProduces.toProduces _ hafp
  -- The envelope contains every realization.
  have hE : ∀ G : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').State,
      (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').Producible G →
      (Tile.Construction.Tower.History.representation (rootCode code) hv' hs').represented
        Tile.Construction.Encoding.GridLayout.slice G.1 = a.1 →
      ∀ p ∈ G.1.support, posCode p ∈ envR code := by
    intro G hG hrep p hp
    exact support_mem_env Tile.Construction.Encoding.GridLayout.slice slice_embed
      (Tile.Construction.Model.Repr.blockScale code.tiles.length) code
      (Tile.Construction.Tower.History.representation (rootCode code) hv' hs') G.1
      (hsim.equivalentProductions.clean G hG) (hrep.trans ha1) p hp
  -- The test recognizes realizations.
  have haccept : ∀ (L : List SeedPlacementCode)
      (G : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').State),
      G.1 = cfg Tile.Construction.Platform.Platform.tileIndex L →
      (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').FiniteProduces
        (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').seedState G →
      (acceptR code L = true ↔
        (Tile.Construction.Tower.History.representation (rootCode code) hv' hs').represented
          Tile.Construction.Encoding.GridLayout.slice G.1 = a.1) := by
    intro L G hG hfp
    have hprod := ATAM.System.FiniteProduces.toProduces _ hfp
    have huses : UsesOnly Tile.Construction.Platform.Platform.platform.tileSet
        (cfg Tile.Construction.Platform.Platform.tileIndex L) := by
      rw [← hG, ← htiles]
      exact G.2.1
    have hclean : (Tile.Construction.Tower.History.representation (rootCode code) hv'
        hs').MapsCleanly
        Tile.Construction.Encoding.GridLayout.slice
            (cfg Tile.Construction.Platform.Platform.tileIndex L) := by
      rw [← hG]
      exact hsim.equivalentProductions.clean G hprod
    rw [hG, ha1]
    exact accept_iff Tile.Construction.Encoding.GridLayout.slice slice_embed
        Tile.Construction.Platform.Platform.tileIndex
      (Tile.Construction.Model.Repr.blockScale code.tiles.length) code hcode (rowR code)
      (Tile.Construction.Tower.History.representation (rootCode code) hv' hs')
      (fun B hB => (Tile.Construction.Native.ExecutableDecoder.decodeRank_native (rootCode code) B
                      hB hv' hs').symm)
      (row_zero (rootCode code)) (fun r i h => row_rootCode_lt code hcode h1 r i h) L huses hclean
  -- The grown program simulates the original target.
  obtain ⟨hv, hsimP⟩ := grow_simulates Tile.Construction.Platform.Platform.tileIndex hglue htiles
      htemp
    (nativeSeedRaw (rootCode code)) hroot hrootNodup hrootValid hsim
    (Tile.Construction.Platform.CanonicalCertificate.certificate (rootCode code) hv' h1' hs').fibers
    (Tile.Construction.Platform.CanonicalCertificate.reseedInvariant (rootCode code) hv' h1' hs')
    a halpha hf (envR code) hE (acceptR code) haccept (compile code) rfl
  rw [hres] at hsimP
  exact adequate_of_rooted code hcode h1 (compile code) rfl rfl hv hsimP

end

end Tile.Construction.Native.ExecutableCompiler



end

section
universe u
open Tile in
open Tile.Construction in
open Tile.Construction.Native in
open Tile.Construction.Native.ExecutableCompiler in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Simulation.CanonicalSingletonRoot in
open Tile.Simulation.SeedListReplay in
open Tile.Simulation.SeedListSearch in
open Tile.Simulation.BlockEnvelope in
open Tile.Construction.Native.ProgramSerialization (decoderRows) in
open Tile.Construction.Native.SeedRaw (nativeSeedRaw) in
open Tile.Construction.Native.SingletonCompiler (compileSingleton) in
theorem solution :
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1),
    ProgramAdequate Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice code hcode (compile code) :=
  @Tile.Construction.Native.ExecutableCompiler.compile_correct_proof
end
