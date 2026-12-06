-- Prove2me | solution 1 for Tile.Construction.Return.RetContact.ret_contact
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:58:54.287229+00:00
-- url     : https://prove2.me/submissions/91591594-a797-4cbf-9bb3-51c55366ea85

import Definitions.hex_f8.hex_ca.Def_Tile_Construction_Return_RetContact
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_51.hex_84.Thm_Tile_Construction_Race_RetFibre_owner_cases_frame
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Construction.Return.SourceLabel
section

set_option autoImplicit false

namespace Tile.Construction.Return.Source

namespace SourceLabel

end SourceLabel

namespace NonCentreLabel

theorem toSource_ne_centre (a : NonCentreLabel) :
    toSource a ≠ SourceLabel.centre := by
  cases a <;> intro h <;> cases h

end NonCentreLabel

theorem decodeWith_eq_centre_iff {n : Nat} (ci : Fin n)
    (other : Fin n → NonCentreLabel) (i : Fin n) :
    decodeWith ci other i = SourceLabel.centre ↔ i = ci := by
  by_cases h : i = ci
  · simp [decodeWith, h]
  · simp only [decodeWith, if_neg h]
    constructor
    · intro he
      exact False.elim ((NonCentreLabel.toSource_ne_centre (other i)) he)
    · intro he
      exact False.elim (h he)

end Tile.Construction.Return.Source



end

-- source: Tile.Construction.Return.RoleData
section

set_option autoImplicit false

namespace Tile.Construction.Return.RoleData

open Tile.Construction.Return.Source

theorem decode_eq_centre_iff (i : Fin 290) :
    decode i = SourceLabel.centre ↔ i = centreIndex := by
  exact Tile.Construction.Return.Source.decodeWith_eq_centre_iff centreIndex decodeNonCentre i

end Tile.Construction.Return.RoleData



end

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

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Labels.ReplaceChunks
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ReplaceChunks

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Select.StoreSpelling (NoStartIn)

theorem concat_cons (c : String) (cs : List String) : concat (c :: cs) = c ++ concat cs := rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- The bytes between two adjacent split points are the middle chunk. -/
theorem middle_copy (s : Slice) {A c T : String} (h : s.copy = A ++ (c ++ T))
    (h' : s.copy = (A ++ c) ++ T) (hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h') :
    (s.slice (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') hle).copy = c := by
  have hh := slice_concat s s.startPos (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')
    (Slice.Pos.startPos_le _) hle
  rw [Slice.slice_startPos, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend h').copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend h).copy_sliceTo_eq] at hh
  exact (String.append_right_inj A).mp hh

/-- The search certificate from the split point after `A`. -/
theorem steps_exist (pat r : String) (hpat : pat ≠ "") (s : Slice) :
    ∀ (cs : List String) (A : String) (h : s.copy = A ++ concat cs), (∀ c ∈ cs, Chunk pat c) →
      ∃ steps, IsValidSearchFrom pat (Slice.Pos.ofEqAppend h) steps ∧
        output r steps = render pat r cs
  | [], A, h, _ => by
      have he : Slice.Pos.ofEqAppend h = s.endPos :=
        (Slice.Pos.splits_ofEqAppend h).eq_endPos_iff.mpr rfl
      refine ⟨[], ?_, rfl⟩
      rw [he]
      exact .endPos
  | c :: cs, A, h, hc => by
      have h' : s.copy = (A ++ c) ++ concat cs := by
        rw [h, concat_cons, String.append_assoc]
      obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs (A ++ c) h'
        (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      have hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h' := by
        change A.utf8ByteSize ≤ (A ++ c).utf8ByteSize
        simp
      have hmid := middle_copy s h h' hle
      by_cases hcp : c = pat
      · refine ⟨.matched (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .matched ?_ hv, ?_⟩
        · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
          refine ⟨A, concat cs, ?_, ?_⟩
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h'
        · simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho]
          simp only [render, List.map_cons, concat_cons, if_pos hcp]
      · have hc' : 0 < c.utf8ByteSize ∧ NoStartIn c pat :=
          (hc c (List.mem_cons_self ..)).resolve_left hcp
        have hlt : Slice.Pos.ofEqAppend h < Slice.Pos.ofEqAppend h' := by
          change A.utf8ByteSize < (A ++ c).utf8ByteSize
          simp only [String.utf8ByteSize_append]
          omega
        have key : s.copy.toByteArray = A.toByteArray ++ (c.toByteArray ++
            (concat cs).toByteArray) := by
          rw [h, concat_cons, String.toByteArray_append, String.toByteArray_append]
        refine ⟨.rejected (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .mismatched hlt ?_ hv, ?_⟩
        · intro q hq hq'
          have hq1 : A.toByteArray.size ≤ q.offset.byteIdx := hq
          have hq2 : q.offset.byteIdx < A.toByteArray.size + c.toByteArray.size := by
            have : q.offset.byteIdx < (A ++ c).utf8ByteSize := hq'
            simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
            omega
          apply noMatch_of_noStartIn pat hpat s c _ hc'.2 _ q hq1 hq2
          intro i hi
          rw [key, getElem?_pos (A.toByteArray ++ (c.toByteArray ++ (concat cs).toByteArray)) _
              (by simp only [ByteArray.size_append]; omega),
            getElem?_pos c.toByteArray i hi,
            ByteArray.getElem_append_right (by omega),
            ByteArray.getElem_append_left (by omega)]
          congr 2
          omega
        · have hs : (s.slice! (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')).copy = c := by
            rw [← Slice.slice_eq_slice! (h := hle)]
            exact hmid
          simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho, hs]
          simp only [render, List.map_cons, concat_cons, if_neg hcp]

/-- **Chunkwise replacement.** -/
theorem replace_chunks (pat r : String) (hpat : pat ≠ "") (cs : List String)
    (hcs : ∀ c ∈ cs, Chunk pat c) :
    (concat cs).replace pat r = render pat r cs := by
  let s := (concat cs).toSlice
  have h0 : s.copy = "" ++ concat cs := by
    rw [String.empty_append]
    exact String.copy_toSlice
  obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs "" h0 hcs
  have hst : Slice.Pos.ofEqAppend h0 = s.startPos :=
    (Slice.Pos.splits_ofEqAppend h0).eq_startPos_iff.mpr rfl
  rw [hst] at hv
  rw [replace_of_certificate (concat cs) pat r hpat steps hv, ho]

/-- A pattern chunk. -/
theorem chunk_pat (pat : String) : Chunk pat pat := Or.inl rfl

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Return.LabelShape
section

set_option autoImplicit false

namespace Tile.Construction.Return.LabelShape

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

/-- `NoStartIn` is closed under concatenation: each mismatch witness stays inside its part. -/
theorem noStart_append {p q pat : String} (hp : NoStartIn p pat)
    (hq : NoStartIn q pat) : NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simpa only [he] using hne

theorem RetPiece.append {p q : String} (hp : RetPiece p) (hq : RetPiece q) :
    RetPiece (p ++ q) := by
  refine ⟨noStart_append hp.1 hq.1, NoByte.append hp.2.1 hq.2.1, ?_⟩
  rw [String.toList_append, List.mem_append, not_or]
  exact ⟨hp.2.2, hq.2.2⟩

theorem retPiece_empty : RetPiece "" := by
  refine ⟨fun q hq => ?_, fun i hi => ?_, by simp⟩
  · simp at hq
  · simp at hi

theorem retPiece_digits : ∀ ds : List Digit, RetPiece (digitsText ds)
  | [] => retPiece_empty
  | d :: ds => by
    refine RetPiece.append ?_ (retPiece_digits ds)
    unfold RetPiece
    cases d <;> decide +kernel

theorem retPiece_body (b : Body) : RetPiece b.spell := by
  cases b with
  | chain family digits =>
    refine RetPiece.append ?_ (RetPiece.append ?_ (retPiece_digits digits))
    · unfold RetPiece
      cases family <;> decide +kernel
    · unfold RetPiece; decide +kernel
  | port name =>
    unfold RetPiece
    cases name <;> decide +kernel

theorem retStem_size {p : String} (hp : RetStem p) : 0 < p.utf8ByteSize := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem retStem_piece {p : String} (hp : RetStem p) : RetPiece p := by
  unfold RetPiece
  rcases hp with rfl | rfl | rfl <;> decide +kernel

/-- **The shape of every return label**, from `Tile.Construction.Return.RoleData.decode`'s
grammar. -/
theorem labelName_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.RoleData.labelName k = "c43-r1-PRB:win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.RoleData.labelName k = "c43-r1-RET:" ++
          (p ++ rest) ∧
        RetStem p ∧ RetPiece rest) := by
  have hclose : RetPiece "]" := by unfold RetPiece; decide +kernel
  unfold Tile.Construction.Return.RoleData.labelName Tile.Construction.Return.RoleData.decode
      Tile.Construction.Return.Source.decodeWith
  by_cases hc : k = Tile.Construction.Return.RoleData.centreIndex
  · rw [if_pos hc]
    have hk1 : k.val = 1 := by rw [hc]; rfl
    exact Or.inr ⟨by omega, "R5-centre-port[", "]", by decide +kernel,
      Or.inr (Or.inr rfl), hclose⟩
  · rw [if_neg hc]
    have hk1 : k.val ≠ 1 := fun h => hc (Fin.ext (by rw [h]; rfl))
    unfold Tile.Construction.Return.RoleData.decodeNonCentre
    by_cases h2 : k.val < 2
    · rw [if_pos h2]
      exact Or.inl ⟨by omega, rfl⟩
    · rw [if_neg h2]
      by_cases h289 : k.val < 289
      · rw [if_pos h289]
        exact Or.inr ⟨by omega, "ret[", (Tile.Construction.Return.BodyGrammar.bodyAt k.val).spell ++
            "]", rfl,
          Or.inl rfl, RetPiece.append (retPiece_body _) hclose⟩
      · rw [if_neg h289]
        exact Or.inr ⟨by omega, "seed-link", "", by decide +kernel, Or.inr (Or.inl rfl),
          retPiece_empty⟩

theorem ret_take8 (tail : String) :
    ("c43-r1-RET:" ++ tail).toList.take 8 = ("c43-r1-RET:" : String).toList.take 8 := by
  rw [String.toList_append, List.take_append,
    show 8 - ("c43-r1-RET:" : String).toList.length = 0 by decide +kernel,
    List.take_zero, List.append_nil]

theorem ret_ne_prb (tail : String) : "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hh := congrArg (fun s : String => s.toList.take 8) he
  simp only [ret_take8] at hh
  exact (by decide +kernel : ("c43-r1-RET:" : String).toList.take 8 ≠
    ("c43-r1-PRB:win-climb[in]" : String).toList.take 8) hh

/-- `stripDriver` on a tagged label: the one leading tag becomes `c43-r1-`, and the text after
it is kept, since no further tag can start in it
(`Tile.Construction.Labels.ReplaceChunks.replace_chunks`). -/
theorem stripDriver_ret (t : String) (ht : NoStartIn t "c43-r1-RET:") (ht0 : 0 < t.utf8ByteSize) :
    Tile.Construction.Return.SourceDecomposition.stripDriver ("c43-r1-RET:" ++ t) = "c43-r1-" ++
        t := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg (ret_ne_prb t)]
  have hpat : ("c43-r1-RET:" : String) ≠ "" := by decide +kernel
  have htne : t ≠ "c43-r1-RET:" := by
    rintro rfl
    obtain ⟨k, hk, -, hne⟩ := ht 0 (by decide +kernel)
    exact hne (by rw [Nat.zero_add])
  have hcat : "c43-r1-RET:" ++ t =
      Tile.Construction.Labels.ReplaceChunks.concat ["c43-r1-RET:", t] := by
    simp [Tile.Construction.Labels.ReplaceChunks.concat]
  rw [hcat, Tile.Construction.Labels.ReplaceChunks.replace_chunks _ _ hpat]
  · simp [Tile.Construction.Labels.ReplaceChunks.render,
      Tile.Construction.Labels.ReplaceChunks.concat, htne]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Tile.Construction.Labels.ReplaceChunks.chunk_pat _
    · exact Or.inr ⟨ht0, ht⟩

/-- The stripped spelling: the PRB substitute, or `c43-r1-`, a stem and a remainder. -/
theorem stripDriver_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
        "c43-r1-win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) =
        ("c43-r1-" ++ p) ++ rest ∧ RetStem p ∧ RetPiece rest) := by
  rcases labelName_shape k with ⟨h0, hl⟩ | ⟨h0, p, rest, hl, hs, hr⟩
  · left
    refine ⟨h0, ?_⟩
    rw [hl]
    simp [Tile.Construction.Return.SourceDecomposition.stripDriver]
  · right
    refine ⟨h0, p, rest, ?_, hs, hr⟩
    rw [hl, stripDriver_ret _ (noStart_append (retStem_piece hs).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hs; omega),
      String.append_assoc]

/-- `stripDriver (labelName k)` in closed, `.replace`-free form: the PRB literal, or `"c43-r1-"`
followed by the text after the 11-character tag. -/
theorem stripDriver_eq (k : Fin 290) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
      if k.val = 0 then "c43-r1-win-climb[in]"
      else "c43-r1-" ++ String.ofList ((Tile.Construction.Return.RoleData.labelName k).toList.drop
              11) := by
  rcases labelName_shape k with ⟨h0, hl⟩ | ⟨h0, p, rest, hl, hs, hr⟩
  · rw [if_pos h0, hl]
    simp [Tile.Construction.Return.SourceDecomposition.stripDriver]
  · rw [if_neg h0, hl, stripDriver_ret _ (noStart_append (retStem_piece hs).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hs; omega),
      String.toList_append,
      List.drop_left' (by decide +kernel : ("c43-r1-RET:" : String).toList.length = 11),
      String.ofList_toList]

/-- No `'#'` character in a stripped label. -/
theorem stripDriver_noHashChar (k : Fin 290) :
    '#' ∉ (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toList := by
  rcases stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, hr⟩ <;> rw [he]
  · decide +kernel
  · rw [String.toList_append, List.mem_append, not_or]
    exact ⟨by rcases hs with rfl | rfl | rfl <;> decide +kernel, hr.2.2⟩

theorem stripDriver_prb :
    Tile.Construction.Return.SourceDecomposition.stripDriver "c43-r1-PRB:win-climb[in]" =
        "c43-r1-win-climb[in]" := by
  simp [Tile.Construction.Return.SourceDecomposition.stripDriver]

section Injective

open Tile.Construction.Return.BodyGrammar

open Tile.Construction.Labels.SourceSpell (ChainFamily)

/-- Two strings that begin with literals neither of which is a prefix of the other differ. -/
theorem append_ne_of_heads {p q x y : String}
    (h : ¬ p.toList <+: q.toList ∧ ¬ q.toList <+: p.toList) : p ++ x ≠ q ++ y := by
  intro he
  have hl := congrArg String.toList he
  rw [String.toList_append, String.toList_append] at hl
  have h2 : q.toList <+: p.toList ++ x.toList := by
    rw [hl]
    exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append p.toList x.toList) h2 with h1 | h1
  exacts [h.1 h1, h.2 h1]

theorem digit_text_length (d : Digit) : d.text.toList.length = 1 := by
  cases d <;> decide +kernel

theorem digit_text_inj (d e : Digit) (h : d.text.toList = e.text.toList) : d = e := by
  revert h
  cases d <;> cases e <;> decide +kernel

theorem digitsText_inj : ∀ {ds es : List Digit}, digitsText ds = digitsText es → ds = es
  | [], [], _ => rfl
  | [], e :: es, h => by
    have hl := congrArg (fun s : String => s.toList.length) h
    simp [digitsText, String.toList_append, digit_text_length] at hl
    omega
  | d :: ds, [], h => by
    have hl := congrArg (fun s : String => s.toList.length) h
    simp [digitsText, String.toList_append, digit_text_length] at hl
  | d :: ds, e :: es, h => by
    have hl := congrArg String.toList h
    simp only [digitsText, String.toList_append] at hl
    obtain ⟨h1, h2⟩ := List.append_inj hl (by rw [digit_text_length, digit_text_length])
    rw [digit_text_inj d e h1, digitsText_inj (String.toList_injective h2)]

theorem tupleText_heads (f g : ChainFamily) (hfg : f ≠ g) :
    ¬ f.tupleText.toList <+: g.tupleText.toList ∧
      ¬ g.tupleText.toList <+: f.tupleText.toList := by
  revert hfg
  cases f <;> cases g <;> decide +kernel

theorem port_text_inj (p q : Port) (h : p.text = q.text) : p = q := by
  revert h
  cases p <;> cases q <;> decide +kernel

theorem port_tuple_heads (p : Port) (f : ChainFamily) :
    ¬ p.text.toList <+: f.tupleText.toList ∧ ¬ f.tupleText.toList <+: p.text.toList := by
  cases p <;> cases f <;> decide +kernel

theorem port_ne_chain (p : Port) (f : ChainFamily) (ds : List Digit) :
    p.text ≠ f.tupleText ++ ("," ++ digitsText ds) := by
  intro he
  refine append_ne_of_heads (x := "") (y := "," ++ digitsText ds) (port_tuple_heads p f) ?_
  rw [String.append_empty]
  exact he

/-- A body is determined by its spelling. -/
theorem Body.spell_inj : ∀ {a b : Body}, a.spell = b.spell → a = b
  | .chain f ds, .chain g es, h => by
    simp only [Body.spell] at h
    by_cases hfg : f = g
    · subst hfg
      have hl := congrArg String.toList h
      simp only [String.toList_append] at hl
      have h2 := List.append_cancel_left (List.append_cancel_left hl)
      rw [digitsText_inj (String.toList_injective h2)]
    · exact absurd h (append_ne_of_heads (tupleText_heads f g hfg))
  | .port p, .port q, h => by
    simp only [Body.spell] at h
    rw [port_text_inj p q h]
  | .chain f ds, .port q, h => by
    simp only [Body.spell] at h
    exact absurd h.symm (port_ne_chain q f ds)
  | .port p, .chain g es, h => by
    simp only [Body.spell] at h
    exact absurd h (port_ne_chain p g es)

theorem wire_ne (x lit : String)
    (hh : ¬ ("c43-r1-RET:ret[" : String).toList <+: lit.toList ∧
      ¬ lit.toList <+: ("c43-r1-RET:ret[" : String).toList) :
    (Tile.Construction.Return.Source.SourceLabel.retWire x).spell ≠ lit := by
  intro he
  refine append_ne_of_heads (x := x ++ "]") (y := "") hh ?_
  rw [String.append_empty, ← he]
  show "c43-r1-RET:ret[" ++ (x ++ "]") = "c43-r1-RET:" ++ ("ret[" ++ (x ++ "]"))
  rw [show ("c43-r1-RET:ret[" : String) = "c43-r1-RET:" ++ "ret[" by decide +kernel,
    String.append_assoc]

/-- A source label is determined by its spelling. -/
theorem spell_injective : Function.Injective Tile.Construction.Return.Source.SourceLabel.spell := by
  intro a b h
  cases a <;> cases b
  all_goals first
    | rfl
    | exact absurd h (by decide +kernel)
    | exact absurd h (wire_ne _ _ (by decide +kernel))
    | exact absurd h.symm (wire_ne _ _ (by decide +kernel))
    | skip
  rename_i x y
  have hl := congrArg String.toList h
  simp only [Tile.Construction.Return.Source.SourceLabel.spell, String.toList_append] at hl
  rw [String.toList_injective
    (List.append_cancel_right (List.append_cancel_left (List.append_cancel_left hl)))]

theorem toSource_injective :
    Function.Injective Tile.Construction.Return.Source.NonCentreLabel.toSource := by
  intro a b h
  cases a <;> cases b <;> simp_all [Tile.Construction.Return.Source.NonCentreLabel.toSource]

theorem decodeNonCentre_cases (i : Fin 290) :
    (i.val < 2 ∧ Tile.Construction.Return.RoleData.decodeNonCentre i = .prbClimb) ∨
    (2 ≤ i.val ∧ i.val < 289 ∧
      Tile.Construction.Return.RoleData.decodeNonCentre i = .retWire (bodyAt i.val).spell) ∨
    (i.val = 289 ∧ Tile.Construction.Return.RoleData.decodeNonCentre i = .seedLink) := by
  have hi := i.isLt
  unfold Tile.Construction.Return.RoleData.decodeNonCentre
  by_cases h2 : i.val < 2
  · exact Or.inl ⟨h2, if_pos h2⟩
  · by_cases h289 : i.val < 289
    · exact Or.inr (Or.inl ⟨by omega, h289, by rw [if_neg h2, if_pos h289]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by rw [if_neg h2, if_neg h289]⟩)

/-- The nine numeral lists used by `bodyAt` have no repeat and the stated length
(lists of at most 91 digit lists; no strings). -/
theorem numerals_nodup : ∀ L ∈ [39, 8, 12, 32, 18, 28, 34, 91],
    (numeralsBelow L).Nodup ∧ (numeralsBelow L).length = L := by
  decide +kernel

theorem idx_numeralAt {L r : Nat}
    (hL : (numeralsBelow L).Nodup ∧ (numeralsBelow L).length = L) (hr : r < L) :
    List.idxOf (numeralAt L r) (numeralsBelow L) = r := by
  have h2 := hL.2
  unfold numeralAt
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact hL.1.idxOf_getElem r (by omega)

theorem port_index_at : ∀ r : Fin 13, portIndex (portAt r.val) = r.val := by
  decide +kernel

theorem bodyIndex_bodyAt {i : Nat} (h2 : 2 ≤ i) (h289 : i < 289) :
    bodyIndex (bodyAt i) = i := by
  have hN := numerals_nodup
  unfold bodyAt
  split_ifs
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 39 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 8 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 12 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 32 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 18 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 28 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 12 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 34 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 91 (by decide)) (by omega)]; omega
  · simp only [bodyIndex]
    have h := port_index_at ⟨i - 276, by omega⟩
    dsimp only at h
    omega

/-- **The 290 return labels are pairwise distinct**, by the grammar. -/
theorem labelName_injective : Function.Injective Tile.Construction.Return.RoleData.labelName := by
  intro a b h
  have hd : Tile.Construction.Return.RoleData.decode a =
      Tile.Construction.Return.RoleData.decode b := spell_injective h
  by_cases ha : a = Tile.Construction.Return.RoleData.centreIndex
  · have hb := (Tile.Construction.Return.RoleData.decode_eq_centre_iff b).mp
      (hd ▸ (Tile.Construction.Return.RoleData.decode_eq_centre_iff a).mpr ha)
    rw [ha, hb]
  have hb : b ≠ Tile.Construction.Return.RoleData.centreIndex := fun hb =>
    ha ((Tile.Construction.Return.RoleData.decode_eq_centre_iff a).mp
      (hd.trans ((Tile.Construction.Return.RoleData.decode_eq_centre_iff b).mpr hb)))
  have ha1 : a.val ≠ 1 := fun h1 => ha (Fin.ext (by rw [h1]; rfl))
  have hb1 : b.val ≠ 1 := fun h1 => hb (Fin.ext (by rw [h1]; rfl))
  have hdn : Tile.Construction.Return.RoleData.decodeNonCentre a =
      Tile.Construction.Return.RoleData.decodeNonCentre b := by
    have h' := hd
    unfold Tile.Construction.Return.RoleData.decode Tile.Construction.Return.Source.decodeWith at h'
    rw [if_neg ha, if_neg hb] at h'
    exact toSource_injective h'
  apply Fin.ext
  rcases decodeNonCentre_cases a with ⟨a2, ea⟩ | ⟨a2, a289, ea⟩ | ⟨a289, ea⟩ <;>
    rcases decodeNonCentre_cases b with ⟨b2, eb⟩ | ⟨b2, b289, eb⟩ | ⟨b289, eb⟩ <;>
    rw [ea, eb] at hdn
  · omega
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · have hbody := congrArg bodyIndex (Body.spell_inj
      (Tile.Construction.Return.Source.NonCentreLabel.retWire.inj hdn))
    rw [bodyIndex_bodyAt a2 a289, bodyIndex_bodyAt b2 b289] at hbody
    exact hbody
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · omega

end Injective

/-- **`stripDriver ∘ labelName` is injective**: stripping the tag loses no information. -/
theorem stripDriver_labelName_injective {a b : Fin 290}
    (h : Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName a) =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName b)) : a = b := by
  have key : ∀ {k : Fin 290} {p rest : String}, RetStem p → RetPiece rest →
      Tile.Construction.Return.RoleData.labelName k = "c43-r1-RET:" ++ (p ++ rest) →
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) = "c43-r1-" ++ (p ++ rest) := by
    intro k p rest hp hr hl
    rw [hl, stripDriver_ret _ (noStart_append (retStem_piece hp).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hp; omega)]
  have prb : ∀ {p rest : String}, RetStem p →
      ("c43-r1-win-climb[in]" : String) ≠ "c43-r1-" ++ (p ++ rest) := by
    intro p rest hp he
    rw [← String.append_assoc] at he
    have he' : ("c43-r1-win-climb[in]" : String) ++ "" = _ := String.append_empty.trans he
    rcases hp with rfl | rfl | rfl <;>
      exact append_ne_of_heads (by decide +kernel) he'
  rcases labelName_shape a with ⟨a0, ha⟩ | ⟨a0, p, r, ha, hp, hr⟩ <;>
    rcases labelName_shape b with ⟨b0, hb⟩ | ⟨b0, q, s, hb, hq, hs⟩
  · exact Fin.ext (by omega)
  · rw [key hq hs hb, ha, stripDriver_prb] at h
    exact absurd h (prb hq)
  · rw [key hp hr ha, hb, stripDriver_prb] at h
    exact absurd h.symm (prb hp)
  · rw [key hp hr ha, key hq hs hb] at h
    have h' := congrArg String.toList h
    simp only [String.toList_append] at h'
    have h'' : p ++ r = q ++ s := String.toList_injective (by
      simp only [String.toList_append]
      exact List.append_cancel_left h')
    exact labelName_injective (by rw [ha, hb, h''])

end Tile.Construction.Return.LabelShape



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

/-- `stripDriver (labelName k)` in closed, `.replace`-free form: the one PRB literal, or
`"c43-r1-"` followed by the text after the 11-character tag. -/
theorem stripDriver_structural (k : Fin 290) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
      if k.val = 0 then "c43-r1-win-climb[in]"
      else "c43-r1-" ++ String.ofList ((Tile.Construction.Return.RoleData.labelName k).toList.drop
              11) :=
  Tile.Construction.Return.LabelShape.stripDriver_eq k

end Tile.Construction.Seed.RootedNative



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

-- source: Tile.Construction.Return.RetNativeJ
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetNativeJ

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

section Source

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Source

section JForm

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L']

end JForm

section Frame

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Race (Race55Source.zp)

theorem rotateDirection_rhoPow_zero (e : Direction 3) : (rhoPow 0).rotateDirection e = e := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- **`rotD` is the direction map of the native spelling**: the face `rotD frame s e` of
`fN frame s t` is the face `e` of `t`, renamed. -/
theorem fN_face (frame s : Fin 4) (t : PhysicalTile) (e : Direction 3) :
    fN frame s t (rotD frame s e) =
      (t e).map (fun g => Tile.Construction.Frames.Frozen.label frame
        (sideName s (Tile.Construction.Return.SourceDecomposition.repairName g))) := by
  by_cases hs : s = 0
  · subst hs
    simp only [fN, sideImg, sideName, if_true, Tile.Construction.Frames.Frozen.tile,
      GlueLift.liftTile, rotD]
    change Option.map _ (Option.map _ (t ((rhoPow frame.val).inverse.rotateDirection
      ((rhoPow frame.val).rotateDirection ((rhoPow 0).rotateDirection e))))) = _
    rw [QuarterTurn.rotateDirection_inverse, rotateDirection_rhoPow_zero]
    cases t e <;> rfl
  · simp only [fN, sideImg, sideName, hs, if_false, Tile.Construction.Frames.Frozen.tile,
      Tile.Construction.Return.Side.sideTile, GlueLift.liftTile, rotD]
    change (((t ((rhoPow s.val).inverse.rotateDirection ((rhoPow frame.val).inverse.rotateDirection
        ((rhoPow frame.val).rotateDirection ((rhoPow s.val).rotateDirection e))))).map _).map _).map
            _ = _
    rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
    cases t e <;> rfl

end Frame

end Tile.Construction.Return.RetNativeJ



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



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

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

end Tile.Construction.Passes.Delay.DepositRepairFibres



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

-- source: Tile.Construction.Tower.StarTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Tower.StarTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

/-- **Lemma ST, inclusion form.** -/
theorem star_fibre_subset_seam (e : Direction 3) (g : String)
    (hN : ∀ u ∈ N, u e ≠ some g) :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) := by
  intro t ht
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre] at ht
  rcases Finset.mem_union.mp ht with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · obtain ⟨hmem, hface⟩ := (mem_newFibre e (some g) t).mp h
    exact absurd hface (hN t hmem)

/-- Rendering keeps every character of the untagged string. -/
theorem render_char (s : String) (t : Fin 4) (n : Nat) (c : Char)
    (h : s.toList[n]? = some c) : (Tile.Construction.Family.F0DelayTagged.render
        (s, t)).toList[n]? = some c := by
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact char_append _ _ n c (char_append _ _ n c h)

theorem gateBase_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  simp only [String.append_assoc]
  exact char_append _ _ 7 'n' (by decide)

end Tile.Construction.Tower.StarTransfer



end

-- source: Tile.Construction.Race.Labels
section

set_option autoImplicit false

namespace Tile.Construction.Race.Labels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositCatalogForeign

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

theorem theta_opposite : ∀ (j s : Fin 4) (d : Direction 3),
    theta j s d.opposite = (theta j s d).opposite := by
  decide

theorem theta_surjective (j s : Fin 4) (e : Direction 3) :
    theta j s ((Race55Source.rot s).symm ((Race55Source.rot j).symm e)) = e := by
  unfold theta
  simp only [Equiv.apply_symm_apply]

theorem raceLabel_eq (j s : Fin 4) (b : BaseLabel) :
    raceLabel j s b =
      Race55Source.baseSpell b ++ "#side" ++ toString s.val ++
          Tile.Construction.Frames.Frozen.suffix j :=
  Tile.Construction.Family.FamNativeCentre.race55_label_eq j (s, b)

theorem OutHead.append {g : String} (h : OutHead g) (t : String) : OutHead (g ++ t) := by
  obtain ⟨h0, h7⟩ := h
  refine ⟨char_append _ _ 0 'c' h0, ?_⟩
  rcases h7 with h7 | h7 | h7 | ⟨h7, h9⟩
  · exact Or.inl (char_append _ _ 7 'e' h7)
  · exact Or.inr (Or.inl (char_append _ _ 7 'R' h7))
  · exact Or.inr (Or.inr (Or.inl (char_append _ _ 7 'w' h7)))
  · exact Or.inr (Or.inr (Or.inr ⟨char_append _ _ 7 'r' h7, char_append _ _ 9 't' h9⟩))

/-- An outgoing head is not a foreign head. -/
theorem OutHead.ne {g l : String} (hg : OutHead g) (hl : ForeignHead l) : l ≠ g := by
  rintro rfl
  obtain ⟨h0, h7⟩ := hg
  rcases hl with h | h | h | ⟨h, h9⟩
  · rw [h0] at h; exact absurd (Option.some.inj h) (by decide)
  · rcases h7 with h7 | h7 | h7 | ⟨h7, -⟩ <;> rw [h7] at h <;>
      exact absurd (Option.some.inj h) (by decide)
  · rcases h7 with h7 | h7 | h7 | ⟨h7, -⟩ <;> rw [h7] at h <;>
      exact absurd (Option.some.inj h) (by decide)
  · rcases h7 with h7 | h7 | h7 | ⟨-, h7⟩
    · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)
    · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)
    · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)
    · rw [h7] at h9; exact absurd (Option.some.inj h9) (by decide)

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

theorem resetStart_chars (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' ∧
      (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[9]? =
          some 's' := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [String.append_assoc]
  exact ⟨char_append _ _ 7 'r' (by decide), char_append _ _ 9 's' (by decide)⟩

theorem tailFork_chars (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' ∧
      (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[9]? =
          some 's' := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [String.append_assoc]
  exact ⟨char_append _ _ 7 'r' (by decide), char_append _ _ 9 's' (by decide)⟩

theorem foreign_render (s : String) (t : Fin 4) (h : ForeignHead s) :
    ForeignHead (Tile.Construction.Family.F0DelayTagged.render (s, t)) := by
  have hc : ∀ n c, s.toList[n]? = some c →
      (Tile.Construction.Family.F0DelayTagged.render (s, t)).toList[n]? = some c :=
    fun n c hn => Tile.Construction.Tower.StarTransfer.render_char s t n c hn
  rcases h with h | h | h | ⟨h, h9⟩
  · exact Or.inl (hc 0 '!' h)
  · exact Or.inr (Or.inl (hc 7 'g' h))
  · exact Or.inr (Or.inr (Or.inl (hc 7 'n' h)))
  · exact Or.inr (Or.inr (Or.inr ⟨hc 7 'r' h, hc 9 's' h9⟩))

theorem final_boundary_foreign (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d, l)) :
    ForeignHead (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  obtain ⟨ph, b, f, z, hk⟩ := key_deposit a
  rw [hk] at hf
  cases z
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
          Tile.Construction.Family.FrameAction.tagAdd,
          Tile.Construction.Passes.Delay.Spelling.spell]
    exact foreign_render _ _ (Or.inr (Or.inr (Or.inr (tailFork_chars _ _ _))))
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    exact foreign_render _ _
        (Or.inr (Or.inr (Or.inl (Tile.Construction.Tower.StarTransfer.gateBase_char _ _))))

/-- **Every face label of a fresh deposit tile has a foreign head.** -/
theorem N_foreign (u : PhysicalTile 3 String) (hu : u ∈ N) (e : Direction 3) (g : String)
    (h : u e = some g) : ForeignHead g := by
  obtain ⟨a, j, i, rfl⟩ := (mem_N_iff u).mp hu
  rcases newTile_boundary_or_fresh a j i e g h with ⟨-, -, rfl⟩ | ⟨n, rfl⟩ | ⟨d, l, hf, -, rfl⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
    exact foreign_render _ _ (Or.inr (Or.inr (Or.inr (resetStart_chars _ _ _))))
  · exact Or.inl (freshRendered_first _ _)
  · exact final_boundary_foreign a j d l hf

/-- One kernel evaluation over the eight literal seam fork keys (48 faces). -/
theorem seamFork_foreign : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p d).toList,
      l.toList[7]? = some 'g' ∨ l.toList[7]? = some 'n' ∨
        (l.toList[7]? = some 'r' ∧ l.toList[9]? = some 's') := by
  decide +kernel

/-- **The U* fibre of an outgoing RACE55 label lies in its U0 fibre, on every face.** -/
theorem star_fibre_subset_U0 (e : Direction 3) (g : String) (hg : OutHead g) :
    starInventory.fibre e (some g) ⊆ Tile.Construction.Labels.Inventory.r5Inventory.fibre e
        (some g) := by
  intro t ht
  have hseam := Tile.Construction.Tower.StarTransfer.star_fibre_subset_seam e g
    (fun u hu he => OutHead.ne hg (N_foreign u hu e g he) rfl) ht
  obtain ⟨hs, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp hseam
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff t).mp hs with
      ⟨h0, -⟩ | ⟨j, p, -, rfl⟩
  · exact Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨h0, hface⟩
  · exfalso
    have hl := seamFork_foreign j p e g (by rw [hface]; simp)
    rcases hl with h | h | h
    · exact OutHead.ne hg (Or.inr (Or.inl h)) rfl
    · exact OutHead.ne hg (Or.inr (Or.inr (Or.inl h))) rfl
    · exact OutHead.ne hg (Or.inr (Or.inr (Or.inr h))) rfl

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

theorem stripDriver_eq_stripped (k : Label) : stripDriver (sourceName k) = stripped k :=
  Tile.Construction.Seed.RootedNative.stripDriver_structural k

theorem stripped_injective : Function.Injective stripped := by
  intro a b hab
  rw [← stripDriver_eq_stripped, ← stripDriver_eq_stripped] at hab
  exact Tile.Construction.Return.LabelShape.stripDriver_labelName_injective hab

/-- No stripped label contains `'#'`. -/
theorem stripped_no_hash : ∀ k : Label, '#' ∉ (stripped k).toList := by
  intro k
  rw [← stripDriver_eq_stripped]
  exact Tile.Construction.Return.LabelShape.stripDriver_noHashChar k

theorem repairName_eq (k : Label) : repairName k = stripped k ++ "#side0" := by
  show stripDriver (sourceName k) ++ "#side0" = _
  rw [stripDriver_eq_stripped]

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem replace_exact (pat replacement : String) (hp : pat ≠ "") :
    pat.replace pat replacement = replacement := by
  have hv : IsValidSearchFrom pat pat.toSlice.startPos
      [.matched pat.toSlice.startPos pat.toSlice.endPos] := by
    apply IsValidSearchFrom.matched
    · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨"", "",
        by simpa using pat.toSlice.splits_startPos,
        by simpa using pat.toSlice.splits_endPos⟩
    · exact .endPos
  rw [replace_of_certificate pat pat replacement hp _ hv]
  simp [output, chunk]

/-- The exact terminal replacement needed by zeroName.
No byte-side condition is used: hx is the small syntactic condition
that the prefix contains no '#'. -/
theorem replace_side0 (x replacement : String)
    (hx : '#' ∉ x.toList) :
    (x ++ "#side0").replace "#side0" replacement =
      x ++ replacement := by
  by_cases hx0 : x = ""
  · subst x
    simpa using replace_exact "#side0" replacement (by decide)
  · have heq : (x ++ "#side0").toSlice.copy =
        x ++ "#side0" := by
      simp
    let p : (x ++ "#side0").toSlice.Pos :=
      Slice.Pos.ofEqAppend heq
    have hpsplit : p.Splits x "#side0" := by
      dsimp [p]
      exact Slice.Pos.splits_ofEqAppend heq
    have hpre : (x ++ "#side0").toSlice.startPos < p := by
      have hstart := (x ++ "#side0").toSlice.splits_startPos
      apply (hstart.lt_iff_exists_eq_append hpsplit).2
      exact ⟨x, hx0, by simp, heq⟩
    have hmatch :
        IsLongestMatchAt "#side0" p
          (x ++ "#side0").toSlice.endPos := by
      apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨x, "",
        by simpa using hpsplit,
        by simpa [heq] using (x ++ "#side0").toSlice.splits_endPos⟩
    have hno :
        ∀ q : (x ++ "#side0").toSlice.Pos,
          (x ++ "#side0").toSlice.startPos ≤ q → q < p →
          ¬ MatchesAt "#side0" q := by
      intro q _ hqp hm
      obtain ⟨pre, post, hqsplit⟩ :=
        ForwardStringSearcher.matchesAt_iff_splits.mp hm
      obtain ⟨middle, hmiddle, hxpre, hsuf⟩ :=
        (hqsplit.lt_iff_exists_eq_append hpsplit).mp hqp
      have hmiddleList : middle.toList ≠ [] := by
        intro hnil
        apply hmiddle
        apply String.toList_injective
        simpa using hnil
      cases hml : middle.toList with
      | nil =>
          exact (hmiddleList hml).elim
      | cons d ds =>
          have hh :=
            congrArg List.head? (congrArg String.toList hsuf)
          have hhead : ('#' : Char) = d := by
            simpa [String.toList_append, hml] using hh
          apply hx
          rw [hxpre, String.toList_append, List.mem_append]
          right
          rw [hml, ← hhead]
          simp
    have hv : IsValidSearchFrom "#side0"
        (x ++ "#side0").toSlice.startPos
        [.rejected (x ++ "#side0").toSlice.startPos p,
          .matched p (x ++ "#side0").toSlice.endPos] := by
      apply IsValidSearchFrom.mismatched hpre
      · intro q hlo hhi
        exact hno q hlo hhi
      · apply IsValidSearchFrom.matched
        · exact hmatch
        · exact .endPos
    have hprefix :
        ((x ++ "#side0").toSlice.slice!
          (x ++ "#side0").toSlice.startPos p).copy = x := by
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
        String.Slice.slice_startPos]
      exact hpsplit.copy_sliceTo_eq
    rw [replace_of_certificate
      (x ++ "#side0") "#side0" replacement (by decide) _ hv]
    simp only [output, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, chunk,
      String.append_empty, hprefix]

end TextCertificates

/-- **The side rename rewrites exactly the trailing `#side0`.** -/
theorem sideName_repairName (s : Fin 4) (k : Label) :
    sideName s (repairName k) = stripped k ++ tag s := by
  by_cases hs : s = 0
  · subst hs
    have ht : tag 0 = "#side0" := by decide
    rw [ht]
    simp only [sideName, if_true, repairName_eq]
  · simp only [sideName, if_neg hs, Tile.Construction.Return.Side.sideLabel, repairName_eq]
    exact replace_side0 (stripped k) _ (stripped_no_hash k)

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

theorem stripped_code_startEdge : ∀ k : Fin 91,
    stripped (code (.startEdge k)) = Tile.Construction.Race.Race55Source.baseSpell
        (.startEdge k) := by
  decide +kernel

theorem stripped_code_climb : stripped (code .climb) =
    Tile.Construction.Race.Race55Source.baseSpell .climb := by
  decide +kernel

theorem stripped_code_aEntry : stripped (code .aEntry) =
    Tile.Construction.Race.Race55Source.baseSpell .aEntry := by
  decide +kernel

theorem stripped_code_ainEdge0 :
    stripped (code .ainEdge0) = Tile.Construction.Race.Race55Source.baseSpell .ainEdge0 := by
  decide +kernel

theorem stripped_code_centre : stripped (code .centre) =
    Tile.Construction.Race.Race55Source.baseSpell .centre := by
  decide +kernel

theorem stripped_code {b : BaseLabel} (hb : RetKind b) :
    stripped (code b) = Tile.Construction.Race.Race55Source.baseSpell b := by
  rcases hb with rfl | ⟨k, rfl⟩ | rfl | rfl | rfl
  · exact stripped_code_climb
  · exact stripped_code_startEdge k
  · exact stripped_code_aEntry
  · exact stripped_code_ainEdge0
  · exact stripped_code_centre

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

theorem stripped_gate : stripped (cdCode .dGate) = "c43-r1-ret[D,gate]" := by decide +kernel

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

theorem rotD_eq_theta : ∀ (j s : Fin 4) (e : Direction 3), rotD j s e = theta j s e := by
  decide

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

theorem row_mem (i : Fin 305) : inventoryTileAt i.val ∈
    Tile.Construction.Return.Generated.tileSet :=
  Tile.Construction.Return.Generated.inventoryTileAt_mem _ i.isLt

attribute [local irreducible] Tile.Construction.Return.Generated.inventoryTileAt startRow

end Tile.Construction.Race.RetFibre



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Return.RetContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Family.Owners

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

open Tile.Construction.Race.Labels

open Tile.Construction.Race.Spell

open Tile.Construction.Race.RetFibre

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem mem_directions : ∀ d : Direction 3, d ∈ directions := by
  rintro ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [directions, Tile.Construction.Return.Generated.xm, Tile.Construction.Return.Generated.xp,
      Tile.Construction.Return.Generated.ym, Tile.Construction.Return.Generated.yp,
          Tile.Construction.Return.Generated.zm,
      Tile.Construction.Return.Generated.zp]

theorem predList_length : predList.length = 305 := by simp [predList]

theorem predOf_lt {i : ℕ} {p : Direction 3} (h : predOf i = some p) : i < 305 := by
  by_contra hi
  rw [predOf, List.getD_eq_default _ _ (by rw [predList_length]; omega)] at h
  cases h

theorem rotD_opposite (j s : Fin 4) (d : Direction 3) :
    rotD j s d.opposite = (rotD j s d).opposite := by
  rw [rotD_eq_theta, rotD_eq_theta, theta_opposite]

theorem rotD_surjective (j s : Fin 4) (e : Direction 3) : ∃ d, rotD j s d = e :=
  ⟨_, by rw [rotD_eq_theta]; exact theta_surjective j s e⟩

theorem outHead_of_retNs {y : String} (h : RetNs y) : OutHead y := by
  obtain ⟨t, ht⟩ := h
  have e : y.toList = 'c' :: '4' :: '3' :: '-' :: 'r' :: '1' :: '-' :: 'r' :: 'e' :: 't' ::
      '[' :: t := by
    rw [← ht]
    rfl
  unfold OutHead
  rw [e]
  simp

theorem retNs_take {y : String} (h : RetNs y) :
    y.toList.take 11 = ("c43-r1-ret[" : String).toList := by
  obtain ⟨t, ht⟩ := h
  rw [← ht]
  rfl

/-- A RACE55 base label spelled in the RET namespace is a RET_START edge, the A entry or the
AIN edge. -/
theorem retNs_baseSpell (b : BaseLabel) (h : RetNs
    (Tile.Construction.Race.Race55Source.baseSpell b)) :
    (∃ k, b = .startEdge k) ∨ b = .aEntry ∨ b = .ainEdge0 := by
  have h11 := retNs_take h
  rw [take11] at h11
  cases b with
  | startEdge k => exact Or.inl ⟨k, rfl⟩
  | aEntry => exact Or.inr (Or.inl rfl)
  | ainEdge0 => exact Or.inr (Or.inr rfl)
  | _ => exact absurd h11 (by simp only [cls11] <;> decide)

theorem sOut91_ne_xp : Tile.Construction.Race.Race55Source.sOut ⟨91, by omega⟩ ≠
    Tile.Construction.Return.Generated.xp := by
  decide

theorem gate_dir (j s : Fin 4) :
    rotD j s Tile.Construction.Return.Generated.yp =
        Tile.Construction.Frames.FrozenBgateSides.inputDir s j := by
  revert j s
  decide

set_option linter.constructorNameAsVariable false in
/-- **Soundness of `retCheck`**: every positive bond of a RET row with an input assignment, at
any frame and side, is its input face, or its successor on the successor's input face: a RET
row with its own input assignment, RACE55 `ain0`, or the side gate. -/
theorem ret_contact_proof (hc : retCheck = true) (i : ℕ) (p : Direction 3) (hp : predOf i = some p)
    (j s : Fin 4) (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (fN j s (inventoryTileAt i)) tile e) :
    (e = rotD j s p ∧ ∃ label : String, fN j s (inventoryTileAt i) (rotD j s p) = some label ∧
      tile (rotD j s p).opposite = some label) ∨
    (∃ k q, predOf k = some q ∧ tile = fN j s (inventoryTileAt k) ∧ e.opposite = rotD j s q) ∨
    (tile = raceTile j s .ain0 ∧ e.opposite = theta j s Tile.Construction.Race.Race55Source.xp) ∨
    (tile = Tile.Construction.Frames.FrozenBgateSides.key s j ∧ e.opposite =
        Tile.Construction.Frames.FrozenBgateSides.inputDir s j) := by
  obtain ⟨label, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ := rotD_surjective j s e
  by_cases hdp : d = p
  · subst hdp
    exact Or.inl ⟨rfl, label, hX, hT⟩
  -- the checker at row `i`, face `d`
  have hX' := hX
  rw [Tile.Construction.Return.RetNativeJ.fN_face] at hX'
  obtain ⟨c, hcd, hlab⟩ := Option.map_eq_some_iff.mp hX'
  rw [sideName_repairName] at hlab
  simp only [retCheck, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hpre, hrows⟩ := hc
  have hrow := hrows i (List.mem_range.mpr (predOf_lt hp))
  rw [hp] at hrow
  have hface := (List.all_eq_true.mp hrow) d (mem_directions d)
  simp only [hdp, decide_false, Bool.false_or, hcd] at hface
  simp only [faceOK, Bool.and_eq_true, decide_eq_true_eq, ne_eq,
    List.all_eq_true] at hface
  obtain ⟨⟨⟨⟨⟨hRet, h41⟩, hstart⟩, h276⟩, h286⟩, hbucket⟩ := hface
  -- the receiver carries the label on the opposite face, in U0
  have hT' : tile (rotD j s d).opposite =
      some ((stripped c ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j) := by
    rw [hT, ← hlab]
    rfl
  have hOut : OutHead ((stripped c ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j) :=
    ((outHead_of_retNs hRet).append _).append _
  have hU0 : tile ∈ r5Inventory.stock :=
    (Tile.Construction.Family.Inventory.mem_fibre.mp (star_fibre_subset_U0 _ _ hOut
      (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨ht, hT'⟩))).1
  rw [← rotD_opposite] at hT'
  rcases owner_cases_frame tile hU0 _ (stripped c) s j (stripped_no_hash c) (Or.inl hRet) hT' with
    ⟨k, hk, hk199, rfl⟩ | ⟨r, rfl⟩ | ⟨hg, rfl⟩
  · -- a repaired RET row
    right; left
    have hT2 := hT'
    rw [Tile.Construction.Return.RetNativeJ.fN_face] at hT2
    obtain ⟨c', hc', hl'⟩ := Option.map_eq_some_iff.mp hT2
    rw [sideName_repairName] at hl'
    unfold Tile.Construction.Frames.Frozen.label at hl'
    obtain ⟨hs, -, -⟩ := tag_parse_frame (stripped_no_hash c') (stripped_no_hash c) s j s j hl'
    have hcc := stripped_injective hs
    subst hcc
    have hq := hpre k hk
    simp only [beq_iff_eq, Bool.or_eq_true, Option.isSome_iff_exists] at hq
    rcases hq with hq | ⟨q, hq⟩
    · exact absurd hq hk199
    have hm := (mem_portFiber _ _ _).mpr ⟨row_mem k, hc'⟩
    change inventoryTileAt k.val ∈ ((indexBucket (Tile.Construction.Return.Generated.directionRows
      d.opposite) (c'.val + 1)).toList.map inventoryTileAt).toFinset at hm
    obtain ⟨k', hk', hkk⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    have hb := hbucket k' hk'
    obtain ⟨hlt, hb⟩ := hb
    have hkk' := inventoryTileAt_inj hlt k.isLt hkk
    subst hkk'
    rw [hq] at hb
    have hqd : q = d.opposite := by simpa using hb
    refine ⟨k.val, q, hq, rfl, ?_⟩
    rw [← rotD_opposite, hqd]
  · -- a RACE55 role
    right; right; left
    rw [rotD_opposite, rotD_eq_theta, ← theta_opposite, raceTile_theta] at hT'
    obtain ⟨b, hb, hbl⟩ := Option.map_eq_some_iff.mp hT'
    rw [target_eq] at hbl
    obtain ⟨hsp, -, -⟩ := tag_parse_frame (baseSpell_no_hash b) (stripped_no_hash c) s j s j hbl
    have hbR : RetNs (Tile.Construction.Race.Race55Source.baseSpell b) := hsp ▸ hRet
    have hkind : RetKind b := by
      rcases retNs_baseSpell b hbR with ⟨k, rfl⟩ | rfl | rfl
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have hcode : code b = c := by
      apply stripped_injective
      rw [stripped_code hkind, hsp]
    rcases retNs_baseSpell b hbR with ⟨k, rfl⟩ | rfl | rfl
    · exfalso
      apply hstart
      rw [← hcode]
      exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    · have hxp : d.opposite = Tile.Construction.Return.Generated.xp := h276 (by rw [← hcode]; rfl)
      have hp' := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp hb
      generalize hbl' : BaseLabel.aEntry = b' at hp'
      generalize hf : d.opposite = f at hp'
      cases hp' with
      | ainIn =>
        refine ⟨rfl, ?_⟩
        rw [rotD_eq_theta, ← theta_opposite, hf]
      | startOut k =>
        exfalso
        unfold Tile.Construction.Race.Race55Source.sOutLabel at hbl'
        split at hbl'
        · rename_i h91
          have hk : k = ⟨91, by omega⟩ := Fin.ext h91
          rw [hk, hxp] at hf
          exact sOut91_ne_xp hf.symm
        · cases hbl'
      | _ =>
        exfalso
        (try unfold Tile.Construction.Race.Race55Source.aInLabel at hbl') <;> (try unfold Tile.Construction.Race.Race55Source.aOutLabel at hbl') <;>
          (try unfold Tile.Construction.Race.Race55Source.sInLabel
                  at hbl') <;> (try split at hbl') <;> cases hbl'
    · exact absurd (by rw [← hcode]; rfl) h41
  · -- the side gate
    right; right; right
    have hcg : c = cdCode .dGate := stripped_injective (hg.trans stripped_gate.symm)
    have hyp : d.opposite = Tile.Construction.Return.Generated.yp := h286 (by rw [hcg]; rfl)
    refine ⟨rfl, ?_⟩
    rw [← rotD_opposite, hyp, gate_dir]

end Tile.Construction.Return.RetContact



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.RetContact in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Return.Generated (Label inventoryTileAt) in
open Tile.Construction.Return.RetNativeJ (rotD fN) in
open Tile.Construction.Return.RetLabels in
open Tile.Construction.Return.RetRows in
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile) in
open Tile.Construction.Race.Labels in
open Tile.Construction.Race.Spell in
open Tile.Construction.Passes.Delay.DepositRepairStock in
set_option linter.constructorNameAsVariable false in
theorem solution :
    ∀ (hc : retCheck = true) (i : ℕ) (p : Direction 3) (hp : predOf i = some p)
    (j s : Fin 4) (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (fN j s (inventoryTileAt i)) tile e),
    (e = rotD j s p ∧ ∃ label : String, fN j s (inventoryTileAt i) (rotD j s p) = some label ∧
      tile (rotD j s p).opposite = some label) ∨
    (∃ k q, predOf k = some q ∧ tile = fN j s (inventoryTileAt k) ∧ e.opposite = rotD j s q) ∨
    (tile = raceTile j s .ain0 ∧ e.opposite = theta j s Tile.Construction.Race.Race55Source.xp) ∨
    (tile = Tile.Construction.Frames.FrozenBgateSides.key s j ∧ e.opposite =
        Tile.Construction.Frames.FrozenBgateSides.inputDir s j) :=
  @Tile.Construction.Return.RetContact.ret_contact_proof
end
