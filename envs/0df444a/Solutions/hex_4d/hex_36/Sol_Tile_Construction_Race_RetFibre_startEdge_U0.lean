-- Prove2me | solution 1 for Tile.Construction.Race.RetFibre.startEdge_U0
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T20:50:44.329486+00:00
-- url     : https://prove2.me/submissions/30b3064e-863a-4164-8207-440244459d8a

import Theorems.hex_01.hex_d4.Thm_Tile_Construction_Race_RetFibre_ret_face
import Theorems.hex_51.hex_84.Thm_Tile_Construction_Race_RetFibre_owner_cases_frame
import Theorems.hex_e4.hex_10.Thm_Tile_Construction_Race_RetFibre_start_receivers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.RowBuckets
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

theorem codeBucketFrom_nil (c k : Nat) : codeBucketFrom c k [] = [] := rfl

theorem codeBucketFrom_cons (c k a : Nat) (as : List Nat) :
    codeBucketFrom c k (a :: as) =
      if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as := rfl

/-- Membership in a bucket: position `i` holds `c`. -/
theorem mem_codeBucketFrom (c : Nat) : ∀ (l : List Nat) (k i : Nat),
    i ∈ codeBucketFrom c k l ↔ k ≤ i ∧ l[i - k]? = some c
  | [], k, i => by
    rw [codeBucketFrom_nil]
    constructor
    · intro h
      simp at h
    · rintro ⟨_, h⟩
      simp at h
  | a :: as, k, i => by
    have ih := mem_codeBucketFrom c as (k + 1) i
    have key : (k ≤ i ∧ (a :: as)[i - k]? = some c) ↔
        ((i = k ∧ a = c) ∨ (k + 1 ≤ i ∧ as[i - (k + 1)]? = some c)) := by
      constructor
      · rintro ⟨hki, h⟩
        rcases Nat.lt_or_ge k i with hlt | hge
        · right
          refine ⟨hlt, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at h
          exact h
        · left
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero] at h
          exact ⟨by omega, Option.some.inj h⟩
      · rintro (⟨hik, hac⟩ | ⟨hlt, h⟩)
        · refine ⟨by omega, ?_⟩
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero, hac]
        · refine ⟨by omega, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact h
    rw [key, codeBucketFrom_cons]
    by_cases hac : a = c
    · rw [if_pos hac, List.mem_cons, ih]
      constructor
      · rintro (hik | h)
        · exact Or.inl ⟨hik, hac⟩
        · exact Or.inr h
      · rintro (⟨hik, _⟩ | h)
        · exact Or.inl hik
        · exact Or.inr h
    · rw [if_neg hac, ih]
      constructor
      · intro h
        exact Or.inr h
      · rintro (⟨_, h⟩ | h)
        · exact absurd h hac
        · exact h

theorem indexBucket_bucketsOf (codes : Array Nat) {n c : Nat} (hc : c < n) :
    indexBucket (bucketsOf codes n) c = (codeBucketFrom c 0 codes.toList).toArray := by
  unfold indexBucket bucketsOf
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hc]
  rfl

theorem indexBucket_bucketsOf_of_le (codes : Array Nat) {n c : Nat} (hc : n ≤ c) :
    indexBucket (bucketsOf codes n) c = #[] := by
  unfold indexBucket bucketsOf
  have hlen : ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).length ≤
      c := by
    rw [List.length_map, List.length_range]
    exact hc
  rw [List.getElem?_toArray, List.getElem?_eq_none hlen]
  rfl

/-- **Membership in a computed bucket.** -/
theorem mem_bucketsOf (codes : Array Nat) (n c i : Nat) :
    i ∈ indexBucket (bucketsOf codes n) c ↔ c < n ∧ codes[i]? = some c := by
  rcases Nat.lt_or_ge c n with hc | hc
  · have hm : i ∈ (codeBucketFrom c 0 codes.toList).toArray ↔
        i ∈ codeBucketFrom c 0 codes.toList := by simp
    rw [indexBucket_bucketsOf codes hc, hm, mem_codeBucketFrom, Nat.sub_zero,
      Array.getElem?_toList]
    constructor
    · intro h
      exact ⟨hc, h.2⟩
    · intro h
      exact ⟨Nat.zero_le i, h.2⟩
  · rw [indexBucket_bucketsOf_of_le codes hc]
    constructor
    · intro h
      simp at h
    · rintro ⟨h, _⟩
      omega

/-- **The computed buckets partition the rows by code** (the conclusion of
`rowBucketSortCheckB_sound`, with no certificate). -/
theorem bucketsOf_sound (count n : Nat) (codes : Array Nat) (hsize : codes.size = count)
    (hbound : ∀ i, i < count → (codes[i]?).getD 0 < n) :
    (∀ code i, i ∈ indexBucket (bucketsOf codes n) code →
      i < count ∧ (codes[i]?).getD 0 = code) ∧
    (∀ i, i < count → i ∈ indexBucket (bucketsOf codes n) ((codes[i]?).getD 0)) := by
  constructor
  · intro code i hi
    obtain ⟨_, h⟩ := (mem_bucketsOf codes n code i).1 hi
    obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp h
    refine ⟨?_, ?_⟩
    · rw [← hsize]
      exact hlt
    · simp only [h, Option.getD_some]
  · intro i hi
    refine (mem_bucketsOf codes n _ i).2 ⟨hbound i hi, ?_⟩
    have hlt : i < codes.size := by
      rw [hsize]
      exact hi
    simp only [Array.getElem?_eq_getElem hlt, Option.getD_some]

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **The receiver fibre of the computed buckets is the port graph of the stock**
(`mem_rowBucketFiber_iff_of_sort` without the sort certificate). -/
theorem mem_rowBucketFiber_bucketsOf
    (stock : Finset (PhysicalTile (d := d) (Label := Label)))
    (decode : Nat → PhysicalTile (d := d) (Label := Label))
    (encode : GluePort Label → Nat) (hencode : Function.Injective encode)
    (direction : Direction d) (count n : Nat) (codes : Array Nat)
    (hstock : ∀ tile, tile ∈ stock ↔ ∃ i, i < count ∧ decode i = tile)
    (hsize : codes.size = count)
    (hcodes : ∀ i, i < count → (codes[i]?).getD 0 = encode (decode i direction))
    (hbound : ∀ port, encode port < n)
    (port : GluePort Label) (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ rowBucketFiber decode encode (bucketsOf codes n) port ↔
      tile ∈ stock ∧ tile direction = port := by
  have hparts := bucketsOf_sound count n codes hsize (fun i hi => by
    rw [hcodes i hi]
    exact hbound _)
  simp only [rowBucketFiber, List.mem_toFinset, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hb := hparts.1 (encode port) i hi
    refine ⟨(hstock _).2 ⟨i, hb.1, rfl⟩, ?_⟩
    exact hencode ((hcodes i hb.1).symm.trans hb.2)
  · rintro ⟨htile, hport⟩
    obtain ⟨i, hi, rfl⟩ := (hstock tile).1 htile
    refine ⟨i, ?_, rfl⟩
    have hc : (codes[i]?).getD 0 = encode port := by rw [hcodes i hi, hport]
    simpa only [hc] using hparts.2 i hi

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem faceCode_injective : Function.Injective faceCode := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

theorem expectedCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    ((expectedCodes direction)[i]?).getD 0 = faceCode (inventoryTileAt i direction) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold expectedCodes
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

theorem expectedCodes_size (direction : Direction 3) :
    (expectedCodes direction).size = stockCount := by
  simp [expectedCodes, tileRows_length]

/-- Port codes are below the bucket count. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

/-- **The computed receiver fibre is the port graph of the stock** (no certificate). -/
theorem directionEntries_of_buckets (direction : Direction 3) :
    indexedDirectionEntries direction
        (rowBucketFiber inventoryTileAt faceCode (directionRows direction)) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_bucketsOf tileSet inventoryTileAt faceCode
    faceCode_injective direction stockCount (labelCount + 1) (expectedCodes direction)
    tileSet_inventory_iff (expectedCodes_size direction)
    (fun i hi => expectedCodes_get direction i hi) faceCode_lt
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

theorem portDirectionEntries_eq (direction : Direction 3) :
    indexedDirectionEntries direction (fun port => portFiber (direction, port)) =
      expectedDirectionEntries direction := by
  have hf : (fun port => portFiber (direction, port)) =
      rowBucketFiber inventoryTileAt faceCode (directionRows direction) := by
    funext port
    rfl
  rw [hf]
  exact directionEntries_of_buckets direction

theorem mem_indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) (port : GluePort Label) (tile : PhysicalTile) :
    ((direction, port), tile) ∈ indexedDirectionEntries direction fiber ↔ tile ∈ fiber port := by
  unfold indexedDirectionEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨port', -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    rw [← (Prod.mk.inj h1).2]
    exact ht'
  · intro ht
    exact ⟨port, Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_expectedDirectionEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ expectedDirectionEntries direction ↔
      tile ∈ tileSet ∧ tile direction = port := by
  unfold expectedDirectionEntries
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t', ht', heq⟩
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    exact ⟨ht', (Prod.mk.inj h1).2⟩
  · rintro ⟨ht, hp⟩
    exact ⟨tile, ht, by rw [hp]⟩

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

open Tile.Geometry.Segments (polyline)

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- The stock rows of the installed RET_START are `startRows`. -/
theorem startT_rows : startT.map Entry.row = startRows := templates_rule.2.1

/-- RET_START has 92 cells. -/
theorem length_startT : startT.length = 92 := by
  have h : startRows.length = 92 := by decide +kernel
  rw [← h, ← startT_rows, List.length_map]

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem a_distinct (k : Fin 55) : aIn k ≠ aOut k := by
  unfold aIn aOut
  split <;> split <;> simp_all [xm, xp, ym, yp]
  all_goals split <;> simp_all [xm, xp, ym, yp]

theorem s_distinct (k : Fin 92) : sIn k ≠ sOut k := by
  unfold sIn sOut
  split <;> split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem a_distinct_rev (k : Fin 55) : aOut k ≠ aIn k := Ne.symm (a_distinct k)

theorem s_distinct_rev (k : Fin 92) : sOut k ≠ sIn k := Ne.symm (s_distinct k)

theorem serial_some (di do_ : Direction 3) (li lo g : BaseLabel)
    (d : Direction 3) (h : di ≠ do_) :
    serial di do_ li lo d = some g ↔ (d = di ∧ g = li) ∨ (d = do_ ∧ g = lo) := by
  by_cases hi : d = di
  · subst d; simp [serial, h, eq_comm]
  · simp [serial, hi, eq_comm]

/-- Exact equivalence, including absence of invented exposed ports. The proof
splits geometric bends rather than enumerating route positions. -/
theorem nativeTile_some_iff (r : Role) (d : Direction 3) (g : BaseLabel) :
    nativeTile r d = some g ↔ Port r d g := by
  constructor
  · intro h
    cases r with
    | fork p =>
      simp only [nativeTile] at h
      split at h
      · obtain rfl := Option.some.inj h; subst d; exact .forkGuide p
      · split at h
        · obtain rfl := Option.some.inj h; subst d; exact .forkReset p
        · split at h
          · obtain rfl := Option.some.inj h; subst d; exact .forkLaunch p
          · contradiction
    | apex p k =>
      rcases (serial_some _ _ _ _ _ _ (a_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .apexIn p k
      · exact .apexOut p k
    | start k =>
      rcases (serial_some _ _ _ _ _ _ (s_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .startIn k
      · exact .startOut k
    | claim =>
      rcases (serial_some _ _ _ _ _ _ (by simp [ym,zp])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .claimIn
      · exact .claimOut
    | ain0 =>
      rcases (serial_some _ _ _ _ _ _ (by simp [xp,xm])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .ainIn
      · exact .ainOut
  · intro h
    cases h <;> simp [nativeTile, serial, a_distinct_rev, s_distinct_rev, xm, xp, ym, yp, zp]

end Tile.Construction.Race.Race55Source



end

-- source: Tile.Construction.Family.FamNativeCentre
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.CommonRaceSourceDecoder (framedClaim)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

noncomputable section

/-- Faces of a source-family generator (the general form of `Race55Source.claim_face`). -/
theorem stringFamily_face (i : Tile.Construction.Race.Race55Source.Index) (d : Direction 3) :
    Tile.Construction.Race.Race55Source.stringFamily.gen i d =
      (Tile.Construction.Race.Race55Source.nativeTile i.2
          ((Tile.Construction.Race.Race55Source.rot i.1).symm d)).map
        (fun g => Tile.Construction.Race.Race55Source.spell (i.1, g)) := by
  simp [Tile.Construction.Race.Race55Source.stringFamily, Tile.Construction.Family.Family.lift,
      Tile.Construction.Family.Family.map, GlueLift.liftTile_apply,
    Tile.Construction.Race.Race55Source.typedFamily, Tile.Construction.Race.Race55Source.typedTile,
        Option.map_map, Function.comp_def]

section Native

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

variable (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode) (frame : Fin 4)

end Native

end

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Family.TipFibreCensus
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative

/-- The RACE55 label of a typed source pair, as a closed form in `baseSpell`. -/
theorem race55_label_eq (j : Fin 4) (g : Tile.Construction.Race.Race55Source.Label) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.spell g) =
      Tile.Construction.Race.Race55Source.baseSpell g.2 ++ "#side" ++ toString g.1.val ++
          Tile.Construction.Frames.Frozen.suffix j := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
  simp only [String.append_assoc]

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Race.ApexEdgeFibre
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Tile.Construction.Race.ApexEdgeSep

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

/-- A character absent from both prefixes separates them. -/
theorem sep_inj {c : Char} :
    ∀ {l₁ l₂ r₁ r₂ : List Char}, c ∉ l₁ → c ∉ l₂ → l₁ ++ c :: r₁ = l₂ ++ c :: r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], b :: l₂, _, _, _, h₂, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₂
  | a :: l₁, [], _, _, h₁, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₁
  | a :: l₁, b :: l₂, r₁, r₂, h₁, h₂, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      obtain ⟨h3, h4⟩ := sep_inj (fun hm => h₁ (List.mem_cons_of_mem _ hm))
        (fun hm => h₂ (List.mem_cons_of_mem _ hm)) hrest
      exact ⟨by rw [hab, h3], h4⟩

/-- `']'` is not a decimal digit of any number. -/
theorem rbrack_not_mem (k : ℕ) : ']' ∉ Nat.toDigits 10 k := by
  intro h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  exact absurd this (by decide)

/-- Decimal digit lists determine the number. -/
theorem toDigits_inj {k k' : ℕ} (h : Nat.toDigits 10 k = Nat.toDigits 10 k') : k = k' := by
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa only [Nat.ofDigitChars_ten_toDigits] using this

/-- **The bracket separator, list form.** -/
theorem repr_bracket_inj {k k' : ℕ} {r r' : List Char}
    (h : (toString k).toList ++ ']' :: r = (toString k').toList ++ ']' :: r') :
    k = k' ∧ r = r' := by
  have e : ∀ n : ℕ, (toString n).toList = Nat.toDigits 10 n := fun n => Nat.toList_repr
  rw [e, e] at h
  obtain ⟨h1, h2⟩ := sep_inj (rbrack_not_mem k) (rbrack_not_mem k') h
  exact ⟨toDigits_inj h1, h2⟩

/-- **The bracket separator, string form**: `a ++ toString k ++ "]" ++ r = a ++ toString k' ++
"]" ++ r'` gives `k = k'` and `r = r'`. -/
theorem repr_bracket_inj_string {a r r' : String} {k k' : ℕ}
    (h : a ++ (toString k ++ ("]" ++ r)) = a ++ (toString k' ++ ("]" ++ r'))) :
    k = k' ∧ r = r' := by
  rw [String.append_right_inj] at h
  have hl := congrArg String.toList h
  simp only [String.toList_append] at hl
  have hb : ("]" : String).toList = [']'] := rfl
  rw [hb, List.singleton_append, List.singleton_append] at hl
  obtain ⟨h1, h2⟩ := repr_bracket_inj hl
  exact ⟨h1, String.toList_inj.mp h2⟩

end Tile.Construction.Race.ApexEdgeSep

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative

open Tile.Construction.Family.FamNativeCentre.Z10BEdgeProof (Head)

section Stem

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)

include hL

end Stem

section Q6E

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)

include hL

end Q6E

section Race

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile parityName)

theorem rlab_eq (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args = "c43-r1-" ++ fam ++ "[" ++
        (String.intercalate "," args ++ "]") := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- The base spelling of a bridge edge, after the stem. -/
theorem baseSpell_apexEdge (p : Bool) (k : Fin 54) :
    Tile.Construction.Race.Race55Source.baseSpell (.apexEdge p k) =
      edgeStem ++ (parityName p ++ ("," ++ (toString k.val ++ "]"))) := by
  simp only [Tile.Construction.Race.Race55Source.baseSpell, rlab_eq, String.intercalate_cons_cons,
    String.intercalate_singleton, edgeStem]
  simp only [String.append_assoc]
  rfl

end Race

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Family.GateFibre2
section

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre2

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Family.GateFibre (G)

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end FLCZ10B

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced Pre)

end CBP

section Q6E

end Q6E

section Ret

open Tile.Construction.Return.SourceDecomposition

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Return.Generated (Label)

theorem split_hash : ∀ {a1 a2 b1 b2 : List Char}, '#' ∉ a1 → '#' ∉ a2 →
    a1 ++ '#' :: b1 = a2 ++ '#' :: b2 → a1 = a2 ∧ b1 = b2
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], c :: a2, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h2
  | c :: a1, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1.symm ▸ List.mem_cons_self) h1
  | c :: a1, c' :: a2, _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e1, e2⟩ := split_hash (fun hm => h1 (List.mem_cons_of_mem _ hm))
      (fun hm => h2 (List.mem_cons_of_mem _ hm)) h
    exact ⟨by rw [e1], e2⟩

theorem tag_digit (s' j s frame : Fin 4)
    (h : toString s'.val ++ Tile.Construction.Frames.Frozen.suffix j = toString s.val ++
        Tile.Construction.Frames.Frozen.suffix frame) :
    s' = s ∧ j = frame := by
  revert h
  fin_cases s' <;> fin_cases j <;> fin_cases s <;> fin_cases frame <;> decide

end Ret

section Assembly

open Tile.Construction.Return.Generated (Label)

end Assembly

end Tile.Construction.Family.GateFibre2



end

-- source: Tile.Construction.Race.Labels
section

set_option autoImplicit false

namespace Tile.Construction.Race.Labels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

/-- **The face law.** -/
theorem raceTile_theta (j s : Fin 4) (r : Role) (d : Direction 3) :
    raceTile j s r (theta j s d) = (nativeTile r d).map (raceLabel j s) := by
  unfold raceTile theta raceLabel
  rw [Tile.Construction.Frames.Frozen.tile_apply,
      Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  simp only [Race55Source.rot, Equiv.symm_apply_apply, Option.map_map]
  rfl

theorem raceLabel_eq (j s : Fin 4) (b : BaseLabel) :
    raceLabel j s b =
      Race55Source.baseSpell b ++ "#side" ++ toString s.val ++
          Tile.Construction.Frames.Frozen.suffix j :=
  Tile.Construction.Family.FamNativeCentre.race55_label_eq j (s, b)

theorem baseSpell_startEdge (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) =
      "c43-r1-ret[('start',)," ++ (toString k.val ++ "]") := by
  simp only [Race55Source.baseSpell, Tile.Construction.Labels.SourceSpell.chain,
      Tile.Construction.Family.FamNativeCentre.rlab_eq,
    String.intercalate_cons_cons, String.intercalate_singleton,
        Tile.Construction.Labels.SourceSpell.ChainFamily.tupleText]
  simp only [String.append_assoc]
  rfl

theorem baseSpell_centre : Race55Source.baseSpell .centre = "c43-r1-R5-centre-port[]" := by
  decide

theorem baseSpell_climb : Race55Source.baseSpell .climb = "c43-r1-win-climb[in]" := (rfl)

theorem baseSpell_aEntry : Race55Source.baseSpell .aEntry = "c43-r1-ret[A,entry]" := by
  decide

theorem baseSpell_ainEdge0 : Race55Source.baseSpell .ainEdge0 = "c43-r1-ret[('Ain',),0]" := (rfl)

end Tile.Construction.Race.Labels



end

-- source: Tile.Construction.Race.Spell
section

set_option autoImplicit false

namespace Tile.Construction.Race.Spell

open Tile.Construction.Race.Race55Source (BaseLabel parityName)

open Tile.Construction.Race.Labels

/-- A prefix of the first factor survives appending. -/
theorem take_of_eq_append {g P rest : String} (h : g = P ++ rest) (n : Nat)
    (hn : n ≤ P.toList.length) : g.toList.take n = P.toList.take n := by
  rw [h, String.toList_append, List.take_append_of_le_length hn]

/-- Two strings with differing literal prefixes differ. -/
theorem ne_of_take {a b P Q ra rb : String} (ha : a = P ++ ra) (hb : b = Q ++ rb) (n : Nat)
    (h1 : n ≤ P.toList.length) (h2 : n ≤ Q.toList.length)
    (hd : P.toList.take n ≠ Q.toList.take n) : a ≠ b := by
  intro hab
  apply hd
  rw [← take_of_eq_append ha n h1, ← take_of_eq_append hb n h2, hab]

theorem take11 (b : BaseLabel) :
    (Race55Source.baseSpell b).toList.take 11 = (cls11 b).toList := by
  cases b with
  | guideFork p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "guide-fork" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | resetTerminal p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "reset-start" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | launchNorth p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "north" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | apexEdge p k =>
    rw [take_of_eq_append (Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge p k) 11
        (by decide)]
    simp only [cls11]; decide
  | centre => rw [baseSpell_centre]; decide
  | climb => rw [baseSpell_climb]; decide
  | startEdge k =>
    rw [take_of_eq_append (baseSpell_startEdge k) 11 (by decide)]
    simp only [cls11]; decide
  | aEntry => rw [baseSpell_aEntry]; decide
  | ainEdge0 => rw [baseSpell_ainEdge0]; decide

/-- Equal spellings have equal constructor heads. -/
theorem cls11_eq {b b' : BaseLabel}
    (h : Race55Source.baseSpell b' = Race55Source.baseSpell b) : cls11 b' = cls11 b := by
  have h11 := congrArg (fun x : String => x.toList.take 11) h
  simp only [take11] at h11
  exact String.toList_injective h11

theorem parity_inj {p p' : Bool} {x x' : String}
    (h : parityName p' ++ x' = parityName p ++ x) : p' = p := by
  cases p' <;> cases p
  · rfl
  · exfalso
    have := congrArg (fun x : String => x.toList.head?) h
    simp [parityName] at this
  · exfalso
    have := congrArg (fun x : String => x.toList.head?) h
    simp [parityName] at this
  · rfl

theorem apexEdge_inj {p p' : Bool} {k k' : Fin 54}
    (h : Race55Source.baseSpell (.apexEdge p' k') = Race55Source.baseSpell (.apexEdge p k)) :
    p' = p ∧ k' = k := by
  rw [Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge,
      Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge,
    String.append_right_inj] at h
  have hp := parity_inj h
  subst hp
  rw [String.append_right_inj, String.append_right_inj] at h
  have h' : ("" : String) ++ (toString k'.val ++ ("]" ++ "")) =
      "" ++ (toString k.val ++ ("]" ++ "")) := by
    simpa only [String.empty_append, String.append_empty] using h
  exact ⟨rfl, Fin.ext (Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string h').1⟩

theorem startEdge_inj {k k' : Fin 91}
    (h : Race55Source.baseSpell (.startEdge k') = Race55Source.baseSpell (.startEdge k)) :
    k' = k := by
  rw [baseSpell_startEdge, baseSpell_startEdge, String.append_right_inj] at h
  have h' : ("" : String) ++ (toString k'.val ++ ("]" ++ "")) =
      "" ++ (toString k.val ++ ("]" ++ "")) := by
    simpa only [String.empty_append, String.append_empty] using h
  exact Fin.ext (Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string h').1

theorem startEdge_ne_aEntry (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) ≠ Race55Source.baseSpell .aEntry :=
  ne_of_take (Q := "c43-r1-ret[A,entry]") (rb := "") (baseSpell_startEdge k)
    (by rw [baseSpell_aEntry, String.append_empty])
    12 (by decide) (by decide) (by decide)

theorem startEdge_ne_ainEdge0 (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) ≠ Race55Source.baseSpell .ainEdge0 :=
  ne_of_take (Q := "c43-r1-ret[('Ain',),0]") (rb := "") (baseSpell_startEdge k)
    (by rw [baseSpell_ainEdge0, String.append_empty])
    14 (by decide) (by decide) (by decide)

theorem aEntry_ne_ainEdge0 :
    Race55Source.baseSpell .aEntry ≠ Race55Source.baseSpell .ainEdge0 := by
  rw [baseSpell_aEntry, baseSpell_ainEdge0]
  decide

/-- **Injectivity at an outgoing label.** -/
theorem baseSpell_inj_out {b b' : BaseLabel} (hb : IsOut b)
    (h : Race55Source.baseSpell b' = Race55Source.baseSpell b) : b' = b := by
  have hc := cls11_eq h
  cases b with
  | guideFork p => exact absurd hb (by simp [IsOut])
  | resetTerminal p => exact absurd hb (by simp [IsOut])
  | launchNorth p => exact absurd hb (by simp [IsOut])
  | apexEdge p k =>
    cases b' with
    | apexEdge p' k' =>
      obtain ⟨rfl, rfl⟩ := apexEdge_inj h
      rfl
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | centre =>
    cases b' with
    | centre => rfl
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | climb =>
    cases b' with
    | climb => rfl
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | startEdge k =>
    cases b' with
    | startEdge k' => rw [startEdge_inj h]
    | aEntry => exact absurd h.symm (startEdge_ne_aEntry k)
    | ainEdge0 => exact absurd h.symm (startEdge_ne_ainEdge0 k)
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | aEntry =>
    cases b' with
    | aEntry => rfl
    | startEdge k' => exact absurd h (startEdge_ne_aEntry k')
    | ainEdge0 => exact absurd h.symm aEntry_ne_ainEdge0
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | ainEdge0 =>
    cases b' with
    | ainEdge0 => rfl
    | startEdge k' => exact absurd h (startEdge_ne_ainEdge0 k')
    | aEntry => exact absurd h aEntry_ne_ainEdge0
    | _ => exact absurd hc (by simp only [cls11] <;> decide)

end Tile.Construction.Race.Spell



end

-- source: Tile.Construction.Return.RetLabels
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetLabels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label)

open Tile.Construction.Return.RoleData (labelName)

open Tile.Construction.Return.SourceDecomposition (stripDriver sourceName repairName)

open Tile.Construction.Return.RetNativeJ (sideName)

/-- A map on `Fin n` whose image list has no repeat is injective. -/
theorem injective_of_nodup_map {n : ℕ} {α : Type} (f : Fin n → α)
    (h : ((List.finRange n).map f).Nodup) : Function.Injective f := by
  intro i j hij
  have hlen : ((List.finRange n).map f).length = n := by simp
  have hi : i.val < ((List.finRange n).map f).length := by rw [hlen]; exact i.isLt
  have hj : j.val < ((List.finRange n).map f).length := by rw [hlen]; exact j.isLt
  have hfi : ((List.finRange n).map f)[i.val]'hi = f i := by simp
  have hfj : ((List.finRange n).map f)[j.val]'hj = f j := by simp
  have key : ((List.finRange n).map f)[i.val]'hi = ((List.finRange n).map f)[j.val]'hj := by
    rw [hfi, hfj, hij]
  exact Fin.ext ((List.getElem_inj h).mp key)

theorem RetNs.append {ℓ : String} (h : RetNs ℓ) (x : String) : RetNs (ℓ ++ x) := by
  unfold RetNs at *
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end TextCertificates

end Tile.Construction.Return.RetLabels



end

-- source: Tile.Construction.Return.RetRows
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt tileRows startT faceCode xm xp ym yp zm zp Entry)

open Tile.Construction.Return.WinnerReturnForced (startHead)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- **The 305 rows are pairwise distinct six-face keys** (one kernel evaluation). -/
theorem rowKeys_nodup :
    ((List.finRange 305).map (fun i : Fin 305 => rowKey (inventoryTileAt i.val))).Nodup := by
  decide +kernel

theorem inventoryTileAt_inj {i j : ℕ} (hi : i < 305) (hj : j < 305)
    (h : inventoryTileAt i = inventoryTileAt j) : i = j := by
  have key : (⟨i, hi⟩ : Fin 305) = ⟨j, hj⟩ :=
    injective_of_nodup_map (fun i : Fin 305 => rowKey (inventoryTileAt i.val)) rowKeys_nodup
      (show rowKey (inventoryTileAt i) = rowKey (inventoryTileAt j) by rw [h])
  exact congrArg Fin.val key

theorem startT_length : startT.length = 92 :=
    Tile.Construction.Return.WinnerReturnForced.length_startT

theorem startRow_eq (k : Fin 92) :
    startRow k = (startT[k.val]'(by rw [startT_length]; exact k.isLt)).row := by
  unfold startRow
  rw [List.getD_eq_getElem]

/-- **Every RET_START row is the coded typed RACE55 `start k` tile.** -/
theorem start_faces : ∀ (k : Fin 92) (e : Direction 3),
    inventoryTileAt (startRow k) e = (nativeTile (.start k) e).map code := by
  decide +kernel

theorem start_row_lt : ∀ e ∈ startT, e.row < 305 := by
  intro e he
  have hr : e.row ∈ Tile.Construction.Return.WinnerReturnForced.startRows := by
    rw [← Tile.Construction.Return.WinnerReturnForced.startT_rows]
    exact List.mem_map_of_mem he
  have h : ∀ r ∈ Tile.Construction.Return.WinnerReturnForced.startRows, r < 305 := by decide +kernel
  exact h _ hr

theorem startRow_lt (k : Fin 92) : startRow k < 305 := by
  rw [startRow_eq]
  exact start_row_lt _ (List.getElem_mem _)

theorem repair_not_start : ∀ i ∈ w11 ++ realC ++ realD, i.val ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : ∀ i ∈ w11 ++ realC ++ realD, i.val ∉
      Tile.Construction.Return.WinnerReturnForced.startRows := by
    decide +kernel
  exact h

end Tile.Construction.Return.RetRows



end

-- source: Tile.Construction.Family.Owners
section

set_option autoImplicit false

namespace Tile.Construction.Family.Owners

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN sideName)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- No RACE55 base spelling contains `'#'`. -/
theorem baseSpell_no_hash : ∀ b : BaseLabel, '#' ∉
    (Tile.Construction.Race.Race55Source.baseSpell b).toList := by
  decide +kernel

end Tile.Construction.Family.Owners



end

-- source: Tile.Construction.Race.RetFibre
section

set_option autoImplicit false

namespace Tile.Construction.Race.RetFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (rotD fN sideName)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Family.Owners

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily sIn sOut sInLabel sOutLabel)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Race.Labels

open Tile.Construction.Race.Spell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem tag_parse_frame {x y : String} (hx : '#' ∉ x.toList) (hy : '#' ∉ y.toList)
    (s' j s j0 : Fin 4)
    (h : x ++ ("#side" ++ toString s'.val) ++ Tile.Construction.Frames.Frozen.suffix j =
      (y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j0) :
    x = y ∧ s' = s ∧ j = j0 := by
  have hl := congrArg String.toList h
  have hh : ("#side" : String).toList = '#' :: ("side" : String).toList := by decide
  simp only [String.toList_append, List.append_assoc, hh, List.cons_append, tag] at hl
  obtain ⟨e1, e2⟩ := Tile.Construction.Family.GateFibre2.split_hash hx hy hl
  refine ⟨String.toList_injective e1, ?_⟩
  have e3 := List.append_cancel_left e2
  exact Tile.Construction.Family.GateFibre2.tag_digit s' j s j0
    (String.toList_injective (by simpa [String.toList_append] using e3))

theorem target_eq (j s : Fin 4) (b : BaseLabel) :
    raceLabel j s b = (Race55Source.baseSpell b ++ tag s) ++
        Tile.Construction.Frames.Frozen.suffix j := by
  rw [raceLabel_eq]
  simp only [tag, String.append_assoc]

open Tile.Construction.Return.Generated (tileSet portFiber receivers) in
theorem mem_portFiber (d : Direction 3) (p : GluePort Label)
    (t : Tile.Construction.Return.Generated.PhysicalTile) :
    t ∈ Tile.Construction.Return.Generated.portFiber (d, p) ↔
      t ∈ Tile.Construction.Return.Generated.tileSet ∧ t d = p := by
  have h := Finset.ext_iff.mp (Tile.Construction.Return.Generated.portDirectionEntries_eq d)
      ((d, p), t)
  rw [Tile.Construction.Return.Generated.mem_indexedDirectionEntries,
    Tile.Construction.Return.Generated.mem_expectedDirectionEntries] at h
  exact h

theorem mem_receivers (cur t : Tile.Construction.Return.Generated.PhysicalTile)
    (out : Direction 3) :
    t ∈ Tile.Construction.Return.Generated.receivers cur out ↔
      ∃ l, cur out = some l ∧ t ∈ Tile.Construction.Return.Generated.tileSet ∧ t out.opposite =
          some l := by
  unfold Tile.Construction.Return.Generated.receivers
  rcases h : cur out with _ | l
  · simp
  · rw [mem_portFiber]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨l, rfl, h1, h2⟩
    · rintro ⟨l', hl', h1, h2⟩
      cases hl'
      exact ⟨h1, h2⟩

/-- The face of a RET_START row. -/
theorem startRow_face (k : Fin 92) (e : Direction 3) :
    inventoryTileAt (startRow k) e = (nativeTile (.start k) e).map code :=
  start_faces k e

theorem race_port (j s : Fin 4) (r : Role) (e : Direction 3) {b : BaseLabel} (hb : IsOut b)
    (h : raceTile j s r (theta j s e) = some (raceLabel j s b)) : Race55Source.Port r e b := by
  rw [raceTile_theta] at h
  obtain ⟨b', hb', hl⟩ := Option.map_eq_some_iff.mp h
  rw [target_eq, target_eq] at hl
  obtain ⟨hs, -, -⟩ := tag_parse_frame (baseSpell_no_hash b') (baseSpell_no_hash b) s j s j hl
  rw [baseSpell_inj_out hb hs] at hb'
  exact (Race55Source.nativeTile_some_iff _ _ _).mp hb'

theorem opposite_ne : ∀ d : Direction 3, d.opposite ≠ d := by decide

theorem startRow_mem (k : Fin 92) : startRow k ∈ startT.map Entry.row :=
  List.mem_map.mpr ⟨_, List.getElem_mem _, (startRow_eq k).symm⟩

theorem row_mem (i : Fin 305) : inventoryTileAt i.val ∈
    Tile.Construction.Return.Generated.tileSet :=
  Tile.Construction.Return.Generated.inventoryTileAt_mem _ i.isLt

attribute [local irreducible] Tile.Construction.Return.Generated.inventoryTileAt startRow

theorem startEdge_U0_proof (j s : Fin 4) (k : ℕ) (hk : k < 91) :
    r5Inventory.fibre (theta j s (sOut ⟨k, by omega⟩).opposite)
        (some (raceLabel j s (.startEdge ⟨k, hk⟩))) ⊆
      {raceTile j s (.start ⟨k + 1, by omega⟩)} := by
  intro t ht
  rw [Tile.Construction.Family.Inventory.mem_fibre] at ht
  obtain ⟨ht1, ht2⟩ := ht
  rw [Finset.mem_singleton]
  have h := ht2
  rw [target_eq] at h
  have hR : RetNs (Race55Source.baseSpell (.startEdge ⟨k, hk⟩)) := by
    rw [baseSpell_startEdge]
    exact (show RetNs "c43-r1-ret[('start',)," by decide).append _
  rcases owner_cases_frame t ht1 _ _ s j (baseSpell_no_hash _) (Or.inl hR) h with
    ⟨i, hi, -, rfl⟩ | ⟨r, rfl⟩ | ⟨hg, -⟩
  · exfalso
    have hc := ret_face j s _ _ (Or.inr (Or.inl ⟨_, rfl⟩)) ht2
    have hcur : inventoryTileAt (startRow ⟨k, by omega⟩) (sOut ⟨k, by omega⟩) =
        some (code (.startEdge ⟨k, hk⟩)) := by
      rw [startRow_face, (Race55Source.nativeTile_some_iff _ _ _).mpr (.startOut _)]
      unfold sOutLabel
      rw [dif_neg (by simp only [Fin.val_mk]; omega)]
      rfl
    have hm := (mem_receivers _ _ _).mpr ⟨_, hcur, row_mem i, hc⟩
    rw [start_receivers k hk, Finset.mem_singleton] at hm
    have h1 := inventoryTileAt_inj i.isLt (startRow_lt _) hm
    apply repair_not_start i hi
    rw [h1]
    exact startRow_mem _
  · have hp := race_port j s r _ (b := .startEdge ⟨k, hk⟩) trivial ht2
    generalize he : (sOut ⟨k, by omega⟩).opposite = e at hp
    generalize hbl : BaseLabel.startEdge ⟨k, hk⟩ = b at hp
    cases hp with
    | startIn k' =>
      unfold sInLabel at hbl
      split at hbl
      · cases hbl
      · rename_i h0
        simp only [BaseLabel.startEdge.injEq, Fin.ext_iff, Fin.val_mk] at hbl
        congr 2
        exact Fin.ext (by simp only [Fin.val_mk]; omega)
    | startOut k' =>
      exfalso
      unfold sOutLabel at hbl
      split at hbl
      · cases hbl
      · simp only [BaseLabel.startEdge.injEq, Fin.ext_iff, Fin.val_mk] at hbl
        have hk' : k' = ⟨k, by omega⟩ := Fin.ext hbl.symm
        rw [hk'] at he
        exact opposite_ne _ he
    | _ =>
      (try unfold Race55Source.aInLabel at hbl) <;> (try unfold Race55Source.aOutLabel at hbl) <;>
        (try unfold sInLabel at hbl) <;> (try unfold sOutLabel at hbl) <;> (try split at hbl) <;> first | (cases hbl; done) | exact absurd he (by decide)
  · exfalso
    apply ne_of_take (Q := "c43-r1-ret[D,gate]") (rb := "") (baseSpell_startEdge ⟨k, hk⟩)
      (by rw [String.append_empty]) 12 (by decide) (by decide) (by decide)
    exact hg

end Tile.Construction.Race.RetFibre



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Race in
open Tile.Construction.Race.RetFibre in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry) in
open Tile.Construction.Return.RetNativeJ (rotD fN sideName) in
open Tile.Construction.Return.RetLabels in
open Tile.Construction.Family.CensusA (RetFree) in
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily sIn sOut sInLabel sOutLabel) in
open Tile.Construction.Native.QT (rhoPow) in
open Tile.Construction.Race.Labels in
open Tile.Construction.Race.Spell in
theorem solution :
    ∀ (j s : Fin 4) (k : ℕ) (hk : k < 91),
    r5Inventory.fibre (theta j s (sOut ⟨k, by omega⟩).opposite)
        (some (raceLabel j s (.startEdge ⟨k, hk⟩))) ⊆
      {raceTile j s (.start ⟨k + 1, by omega⟩)} :=
  @Tile.Construction.Race.RetFibre.startEdge_U0_proof
end
