-- Prove2me | solution 1 for Tile.Construction.Intake.DeliveryPrefixStock.fup_segment_stock
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:48:24.570057+00:00
-- url     : https://prove2.me/submissions/be1609ef-86b4-4cd1-8241-8d8e04bc80d1

import Definitions.hex_7b.hex_ee.Def_Tile_Construction_Passes_Fup_RouteShiftBase
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Theorems.hex_1a.hex_a2.Thm_Tile_Construction_Passes_Fup_G4Faces_handover
import Theorems.hex_0e.hex_99.Thm_Tile_Construction_Passes_Fup_G4Rows_bucketG_shift
import Theorems.hex_90.hex_64.Thm_Tile_Construction_Passes_Fup_ReturnCheckE_seg_e
import Theorems.hex_72.hex_14.Thm_Tile_Construction_Passes_Fup_TemplateTables_seg_route0
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
import Theorems.hex_b1.hex_51.Thm_Tile_Construction_Passes_Fup_RestrictAnchorCert_generated_anchor_nodup

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

theorem side_unframed (a : String) (s : Fin 4) : Unframed (side a s) := by
  apply unframed_of_penult
  change penult (a ++ ("#side" ++ toString s.val)) ≠ some 'F'
  rw [penult_append a (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)]
  ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide

/-- The terminal-specific F suffix argument, valid although terminal queries are non-Closed. -/
theorem framed_mode_ne_side (a b : String) (travel : Bool) (j k s : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame (side b s) k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed (mode_nonclosed_unframed a travel).2
    (side_unframed b s) h
  change a ++ (if travel then "~T" else "~D") =
    b ++ ("#side" ++ toString s.val) at hab
  have hd := congrArg lastChar hab
  rw [lastChar_append a (by cases travel <;> decide),
    lastChar_append b (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)] at hd
  cases travel <;> ((rcases fin_four_cases s with h | h | h | h <;> subst s))
  all_goals exact absurd hd (by decide)

end Tile.Construction.Labels.SourceLabelGrammar



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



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

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A bucket lists its positions in increasing order. -/
theorem codeBucketFrom_sorted (c : Nat) : ∀ (l : List Nat) (k : Nat),
    (codeBucketFrom c k l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: as, k => by
      rw [codeBucketFrom_cons]
      have ih := codeBucketFrom_sorted c as (k + 1)
      split
      · exact List.Pairwise.cons
          (fun j hj => by have := ((mem_codeBucketFrom c as (k + 1) j).mp hj).1; omega) ih
      · exact ih

/-- **Every bucket is strictly increasing.** -/
theorem indexBucket_bucketsOf_sorted (codes : Array Nat) (n c : Nat) :
    (indexBucket (bucketsOf codes n) c).toList.Pairwise (· < ·) := by
  by_cases hc : c < n
  · rw [indexBucket_bucketsOf codes hc]
    exact codeBucketFrom_sorted c codes.toList 0
  · rw [indexBucket_bucketsOf_of_le codes (by omega)]
    exact List.Pairwise.nil

end Tile.Checker.FiniteSingletonTrace



end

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_stock_image {j : Fin 4} {F : Tile.Construction.Family.Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



end

-- source: Tile.Construction.Passes.Fup.IdentityTiles
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityTiles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (step written)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag' relabel stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles)

/-- The identity transition writes the bit it reads. -/
theorem written_idS (b : Bool) : written idS b = b :=
  Tile.Construction.Passes.Lift.CopyFamily.identity_written b

theorem rtL_eq (p : Parity) : rtL p = routeLab p := by
  funext l
  change (if l = .resetStart then Sum.inl (tag' p idS false (step idS false) .reset)
      else Sum.inr (tagR p .D l)) =
    (if l = .resetStart then Sum.inl (tag' p idS false idS .reset) else Sum.inr (tagR p .D l))
  rw [step_idS]

theorem routeTiles_eq (p : Parity) : routeTiles p = idRouteTiles p := by
  unfold routeTiles idRouteTiles
  rw [rtL_eq]

theorem routeLab_state (p : Parity) (l : LR) : IdState (routeLab p l) := by
  unfold routeLab
  split
  · exact True.intro
  · exact True.intro

end Tile.Construction.Passes.Fup.IdentityTiles



end

-- source: Tile.Construction.Passes.Fup.TypedTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 templatesP stationTiles routeTiles tileBitDep faces)

theorem rowOf_lt (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    rowOf t < templates0.length :=
  List.findIdx_lt_length_of_exists ⟨faces t, h, decide_eq_true rfl⟩

/-- **The link**: a tile of the pass sits at its row. -/
theorem rowOf_link (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    templates0[rowOf t]? = some (faces t) := by
  have hl := rowOf_lt t h
  unfold rowOf at hl ⊢
  rw [List.getElem?_eq_getElem hl]
  exact congrArg some (of_decide_eq_true (List.findIdx_getElem (w := hl)))

theorem mem_templatesP_station0 (p : Parity) (m : MoveL)
    (hm : m ∈ stationL p false false) : faces (relabel (stL p false) m.2) ∈ templatesP p := by
  unfold templatesP stationTiles
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun m => relabel (stL p false) m.2) hm)))

theorem mem_templatesP_route (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈
        templatesP p := by
  unfold templatesP routeTiles
  exact List.mem_map_of_mem (List.mem_append_right _
    (List.mem_map_of_mem (f := fun m => relabel (rtL p) m.2) hm))

theorem station1B_even : station1B .even = true := by decide +kernel

theorem station1B_odd : station1B .odd = true := by decide +kernel

theorem station1B_all (p : Parity) : station1B p = true := by
  cases p
  · exact station1B_even
  · exact station1B_odd

theorem mem_templatesP_station1 (p : Parity) (m : MoveL)
    (hm : m ∈ stationL p true true) : faces (relabel (stL p true) m.2) ∈ templatesP p := by
  have ht : relabel (stL p true) m.2 ∈ stationTiles p true :=
    List.mem_map_of_mem (f := fun m => relabel (stL p true) m.2) hm
  have h := List.all_eq_true.mp (station1B_all p) _ ht
  unfold templatesP
  rcases Bool.or_eq_true_iff.mp h with hb | hc
  · exact List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨ht, hb⟩)))
  · obtain ⟨u, hu, he⟩ := List.any_eq_true.mp hc
    rw [← of_decide_eq_true he]
    exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hu))

theorem mem_templates0_of {p : Parity} {r : List (Option FLab)} (h : r ∈ templatesP p) : r ∈
    templates0 := by
  unfold templates0
  cases p
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem stationT_mem (p : Parity) (b : Bool) (m : MoveL)
    (hm : m ∈ stationL p b b) : faces (relabel (stL p b) m.2) ∈ templates0 := by
  cases b
  · exact mem_templates0_of (mem_templatesP_station0 p m hm)
  · exact mem_templates0_of (mem_templatesP_station1 p m hm)

theorem route_mem (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈ templates0 :=
  mem_templates0_of (mem_templatesP_route p m hm)

/-- **The station link**: entry `e` of station `b` is the move `m`, and its row holds `m`'s tile. -/
theorem stationT_link (p : Parity) (b : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ stationT p b) :
    ∃ m ∈ stationL p b b, e = entOf 0 (stL p b) m ∧
      templates0[e.2.2.2]? = some (faces (relabel (stL p b) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact ⟨m, hm, rfl, rowOf_link _ (stationT_mem p b m hm)⟩

theorem firstT_link (p : Parity) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ firstT p) :
    ∃ m ∈ TR, e = entOf (-31) (rtL p) m ∧ templates0[e.2.2.2]? =
        some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hm)))

theorem segT_link (p : Parity) (east : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ segT p east) :
    ∃ m ∈ LoR east ++ WR, e = entOf (-31) (rtL p) m ∧
      templates0[e.2.2.2]? = some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append] at hm ⊢
  cases east <;> rcases hm with hm | hm <;> simp [hm]

theorem headT_link (p : Parity) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ headT p) :
    ∃ m ∈ HR, e = entOf 1 (rtL p) m ∧ templates0[e.2.2.2]? =
        some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append]
  exact Or.inr hm

end Tile.Construction.Passes.Fup.TypedTables



end

-- source: Tile.Construction.Family.ApexSeamF0GuideFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Family.ApexSeamF0GuideFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The unchanged guide face of every old terminal fork (as in `P5SeamRuntimePreservation`). -/
theorem oldFork_guide (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm) =
      some (Tile.Construction.Frames.Frozen.label j (guideLabel p)) := by
  fin_cases j <;> cases p <;> decide +kernel

theorem guideHead_prefix : ∀ p : Bool, (guideHead p).toList <+: (guideLabel p).toList := by
  decide +kernel

theorem GStem.lit {l : String} (h : GSep l) : GStem l := ⟨l, "", h, by simp⟩

theorem GStem.append {l : String} (h : GStem l) (x : String) : GStem (l ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem utf8Encode_data_toList (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  rw [List.utf8Encode, List.data_toByteArray, List.toList_toArray]

/-- **Transfer.** A successful ASCII decode of the UTF-8 bytes of `l` returns `l`. -/
theorem asciiDecode_flatMap :
    ∀ (l cs : List Char), asciiDecode (l.flatMap String.utf8EncodeChar) = some cs → l = cs
  | [], cs, h => by
      simp only [List.flatMap_nil, asciiDecode, Option.some.injEq] at h
      exact h
  | c :: l, cs, h => by
      rw [List.flatMap_cons] at h
      unfold String.utf8EncodeChar at h
      dsimp only at h
      split_ifs at h with h1 h2 h3
      · simp only [List.cons_append, List.nil_append, asciiDecode] at h
        have hlt : (UInt8.ofNat c.val.toNat).toNat < 128 := by
          rw [UInt8.toNat_ofNat']
          omega
        rw [if_pos hlt] at h
        obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [asciiDecode_flatMap l cs' hcs']
        have hn : (UInt8.ofNat c.val.toNat).toNat = c.toNat := by
          rw [UInt8.toNat_ofNat', Char.toNat_val]
          rw [← Char.toNat_val]
          omega
        rw [hn, Char.ofNat_toNat]
      all_goals
        simp only [List.cons_append, asciiDecode] at h
        rw [if_neg (by rw [UInt8.toNat_ofNat']; omega)] at h
        cases h

theorem asciiDecode_toList (s : String) (cs : List Char)
    (h : asciiDecode s.toByteArray.data.toList = some cs) : s.toList = cs := by
  rw [← String.utf8Encode_toList, utf8Encode_data_toList] at h
  exact asciiDecode_flatMap _ _ h

theorem guideHead_false_toList : (guideHead false).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[',
      'e', ',', 'P'] := by decide +kernel

theorem guideHead_true_toList : (guideHead true).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[',
      'o', ',', 'P'] := by decide +kernel

theorem gsepB_spec (l : String) (h : gsepB l = true) : GSep l := by
  unfold gsepB at h
  split at h
  · rename_i cs hcs
    rw [← asciiDecode_toList l cs hcs] at h
    simp only [incomparable, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.isPrefixOf_iff_prefix, Bool.eq_false_iff, ne_eq] at h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [guideHead_false_toList]; exact fun hp => h.1.2 (by simpa using hp)
    · rw [guideHead_false_toList]; exact fun hp => h.1.1 (by simpa using hp)
    · rw [guideHead_true_toList]; exact fun hp => h.2.2 (by simpa using hp)
    · rw [guideHead_true_toList]; exact fun hp => h.2.1 (by simpa using hp)
  · cases h

theorem GStem.litB {l : String} (h : gsepB l = true) : GStem l := GStem.lit (gsepB_spec l h)

/-- **Stemmed labels are guide-free**, in every pair of frames. -/
theorem GStem.guideFree {l : String} (hl : GStem l) : GuideFree l := by
  obtain ⟨h, rest, hsep, rfl⟩ := hl
  intro s j p heq
  have hlist := congrArg String.toList heq
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append, List.append_assoc]
      at hlist
  have hh : h.toList <+: (guideLabel p).toList ++ (Tile.Construction.Frames.Frozen.suffix
      j).toList :=
    ⟨_, hlist⟩
  have hg : (guideHead p).toList <+: (guideLabel p).toList ++
      (Tile.Construction.Frames.Frozen.suffix j).toList :=
    (guideHead_prefix p).trans (List.prefix_append _ _)
  rcases List.prefix_or_prefix_of_prefix hh hg with h' | h'
  · cases p
    · exact hsep.1.1 h'
    · exact hsep.2.1 h'
  · cases p
    · exact hsep.1.2 h'
    · exact hsep.2.2 h'

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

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

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

end Tile.Construction.Family.ApexSeamF0GuideFree



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_map_opt {α β : Type} (f : α → β) (L : List (Option α)) (i : ℕ) :
    (L.map (Option.map f)).getD i none = (L.getD i none).map f := by
  rw [getD_eq', getD_eq', List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some a => rfl

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

/-- Entry `n i + r` of a `flatMap` of lists of length `n` is entry `r` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ (L : List α) (i r : ℕ), r < n → (L.flatMap f)[n * i + r]? = L[i]?.bind fun a => (f a)[r]?
  | [], _, _, _ => by simp
  | a :: L, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by
          rw [hf, Nat.mul_zero, Nat.zero_add]; exact hr)]
      simp
  | a :: L, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.left_distrib]; omega), hf,
        show n * (i + 1) + r - n = n * i + r by rw [Nat.left_distrib]; omega,
        getElem?_flatMap_const n f hf L i r hr]
      simp

theorem finRange9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

theorem finRange9_get : ∀ (j : ℕ) (hj : j < 9), (List.finRange 9)[j]? = some ⟨j, hj⟩
  | 0, _ => by rw [finRange9]; rfl
  | 1, _ => by rw [finRange9]; rfl
  | 2, _ => by rw [finRange9]; rfl
  | 3, _ => by rw [finRange9]; rfl
  | 4, _ => by rw [finRange9]; rfl
  | 5, _ => by rw [finRange9]; rfl
  | 6, _ => by rw [finRange9]; rfl
  | 7, _ => by rw [finRange9]; rfl
  | 8, _ => by rw [finRange9]; rfl
  | _ + 9, h => absurd h (by omega)

/-- **The fields of an encoded row are its face codes.** -/
theorem tileRowsG_get? (s : ℕ) (h : s < 7886) :
    tileRowsG[s]? = some ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h' : s < stockRowsT.length := by rw [stockRowsT_length]; exact h
  unfold tileRowsG
  rw [List.getElem?_map, List.getElem?_eq_getElem h', ← getD_of_lt stockRowsT [] s h'] <;> rfl

/-- Row `876 j + r` of the FUP rows is template `r` in pass `j`. -/
theorem fupRows_get (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    fupRows[876 * j + r]? = (templates0[r]?).map fun t => t.map (Option.map (passLab ⟨j, hj⟩)) := by
  rw [fupRows_eq, getElem?_flatMap_const 876 passBlock passBlock_length (List.finRange 9) j r hr,
    finRange9_get j hj, Option.bind_some]
  unfold passBlock
  rw [List.getElem?_map]

theorem stockRowsT_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    stockRowsT.getD (876 * j + r) [] = (templates0.getD r []).map
        (Option.map (passLab ⟨j, hj⟩)) := by
  have hlt : 876 * j + r < fupRows.length := by rw [fupRows_length]; omega
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  rw [getD_eq' stockRowsT, getD_eq' templates0, stockRowsT_def, List.getElem?_append_left hlt,
    fupRows_get j hj r hr, List.getElem?_eq_getElem hr'] <;> rfl

theorem stockRowsT_fan (k : ℕ) :
    stockRowsT.getD (7884 + k) [] = [fanRowT .even, fanRowT .odd].getD k [] := by
  have hle : fupRows.length ≤ 7884 + k := by rw [fupRows_length]; omega
  rw [getD_eq' stockRowsT, getD_eq' [fanRowT .even, fanRowT .odd], stockRowsT_def,
    List.getElem?_append_right hle, fupRows_length, Nat.add_sub_cancel_left]

theorem stockRowsT_out (s : ℕ) (hs : 7886 ≤ s) : stockRowsT.getD s [] = [] :=
  List.getD_eq_default _ _ (by rw [stockRowsT_length]; exact hs)

/-- **The labels of a pass row**: pass `j` of the template's labels. -/
theorem labG_pass (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    labG (876 * j + r) i = (tlab r i).map (passLab ⟨j, hj⟩) := by
  unfold labG faceAt tlab
  rw [stockRowsT_pass j hj r hr, getD_map_opt]

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

theorem nextLab_lt (j : ℕ) (hj : j < 8) (p : Parity) :
    nextLab ⟨j, by omega⟩ p = .pass ⟨j + 1, by omega⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (show j + 1 < 9 by omega) h

theorem nextLab_zero (p : Parity) : nextLab 0 p = .pass ⟨1, by decide⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (by decide) h

theorem nextLab_last (p : Parity) : nextLab ⟨8, by decide⟩ p = .fan p.flip := by
  unfold nextLab
  split
  · rename_i h
    exact absurd h (by decide)
  · rfl

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem K_nonlaunch (x : FLab) (hl : isLaunch x = false) : enc (passLab 0 x) = enc0 x := by
  rw [passLab_of 0 x hl]
  show 876 * (0 : Fin 9).val + enc0 x = enc0 x
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  omega

theorem K_launch (p : Parity) (k : RouteKey) :
    enc (passLab 0 (.inr (p, k, .launch))) = 876 + enc0 (luLab p.flip) := by
  show enc (nextLab 0 p) = 876 + enc0 (luLab p.flip)
  rw [nextLab_zero]
  show 876 * 1 + enc0 (luLab p.flip) = 876 + enc0 (luLab p.flip)
  omega

/-- **The pass-`0` code of a face**: blank, a non-launch label (`enc0 x + 1 ≤ 876`), or a launch,
which carries pass `1`'s LU code (`877 + enc0 (luLab p.flip)`). -/
theorem c0_cases (r i : ℕ) (hr : r < 876) :
    (tlab r i = none ∧ c0 r i = 0) ∨
    (∃ x, tlab r i = some x ∧ isLaunch x = false ∧ c0 r i = enc0 x + 1 ∧ enc0 x < 876) ∨
    (∃ (p : Parity) (k : RouteKey), tlab r i = some (.inr (p, k, .launch)) ∧
      c0 r i = 877 + enc0 (luLab p.flip)) := by
  cases ht : tlab r i with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold c0
    rw [ht] <;> rfl
  | some x =>
    right
    cases hl : isLaunch x with
    | false =>
      left
      have hs := enc0_spec x (tlab_occ r i hr x ht) hl
      refine ⟨x, rfl, hl, ?_, hs.1⟩
      unfold c0
      rw [ht]
      show enc (passLab 0 x) + 1 = enc0 x + 1
      rw [K_nonlaunch x hl]
    | true =>
      right
      rcases x with g | ⟨p, k, l⟩
      · cases hl
      · cases l
        all_goals try (cases hl; done)
        refine ⟨p, k, rfl, ?_⟩
        unfold c0
        rw [ht]
        show enc (passLab 0 (.inr (p, k, .launch))) + 1 = 877 + enc0 (luLab p.flip)
        rw [K_launch p k]
        omega

theorem c0_le (r i : ℕ) (hr : r < 876) : c0 r i ≤ 1752 := by
  rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, -, h⟩
  · omega
  · omega
  · have := enc0_lu_lt p.flip
    omega

/-- **A pass row carries the pass-`0` code shifted by `876` per pass** (except a launch face in the
last pass). -/
theorem codeG_shift (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) (h : j < 8 ∨ c0 r i ≤ 876) :
    codeG (876 * j + r) i = if c0 r i = 0 then 0 else c0 r i + 876 * j := by
  have hL : codeG (876 * j + r) i = portCode ((tlab r i).map (passLab ⟨j, hj⟩)) := by
    unfold codeG
    rw [labG_pass j hj r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨ht, h0⟩ | ⟨x, ht, hl, h0, -⟩ | ⟨p, k, ht, h0⟩
  · rw [ht, if_pos h0] <;> rfl
  · have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (passLab ⟨j, hj⟩ x) + 1 = enc0 x + 1 + 876 * j
    rw [passLab_of ⟨j, hj⟩ x hl]
    show 876 * j + enc0 x + 1 = enc0 x + 1 + 876 * j
    omega
  · have hj8 : j < 8 := by omega
    have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (nextLab ⟨j, hj⟩ p) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    rw [nextLab_lt j hj8 p]
    show 876 * (j + 1) + enc0 (luLab p.flip) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    omega

/-- Pass `0` reads its own codes. -/
theorem codeG_base (r i : ℕ) (hr : r < 876) : codeG r i = c0 r i := by
  have h := codeG_shift 0 (by decide) r i hr (Or.inl (by decide))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]
  split_ifs with h0 <;> omega

/-- A launch face in the last pass carries FAN's launch code. -/
theorem codeG_last_launch (r i : ℕ) (hr : r < 876) (hl : 877 ≤ c0 r i) :
    7885 ≤ codeG (876 * 8 + r) i ∧ codeG (876 * 8 + r) i ≤ 7886 := by
  have hL : codeG (876 * 8 + r) i = portCode ((tlab r i).map (passLab ⟨8, by decide⟩)) := by
    unfold codeG
    rw [labG_pass 8 (by omega) r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨-, h0⟩ | ⟨x, -, -, h0, hlt⟩ | ⟨p, k, ht, -⟩
  · omega
  · omega
  · rw [ht]
    show 7885 ≤ enc (nextLab ⟨8, by decide⟩ p) + 1 ∧ enc (nextLab ⟨8, by decide⟩ p) + 1 ≤ 7886
    rw [nextLab_last p]
    cases p <;> decide

/-- FAN's launch rows carry blank faces and FAN codes only. -/
theorem fanRow_code (p : Parity) : ∀ i : ℕ,
    portCode ((fanRowT p).getD i none) = 0 ∨
      (7885 ≤ portCode ((fanRowT p).getD i none) ∧ portCode ((fanRowT p).getD i none) ≤ 7888)
  | 0 => by cases p <;> decide
  | 1 => by cases p <;> decide
  | 2 => by cases p <;> decide
  | 3 => by cases p <;> decide
  | 4 => by cases p <;> decide
  | 5 => by cases p <;> decide
  | i + 6 => by
      rw [List.getD_eq_default _ _ (show (fanRowT p).length ≤ i + 6 by show 6 ≤ i + 6; omega)]
      left
      rfl

theorem codeG_fan (k i : ℕ) (hk : k < 2) :
    codeG (7884 + k) i = 0 ∨ (7885 ≤ codeG (7884 + k) i ∧ codeG (7884 + k) i ≤ 7888) := by
  unfold codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact fanRow_code .even i
  · exact fanRow_code .odd i

/-- **A stock row's code, from its pass and template.** -/
theorem codeG_decomp (s e : ℕ) (hs : s < 7884) :
    (c0 (s % 876) e = 0 ∧ codeG s e = 0) ∨
    (c0 (s % 876) e ≠ 0 ∧ (s / 876 < 8 ∨ c0 (s % 876) e ≤ 876) ∧
      codeG s e = c0 (s % 876) e + 876 * (s / 876)) ∨
    (s / 876 = 8 ∧ 877 ≤ c0 (s % 876) e ∧ 7885 ≤ codeG s e ∧ codeG s e ≤ 7886) := by
  have hr : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : s / 876 < 9 := by omega
  have hdm : 876 * (s / 876) + s % 876 = s := Nat.div_add_mod s 876
  by_cases hc : s / 876 < 8 ∨ c0 (s % 876) e ≤ 876
  · have h := codeG_shift (s / 876) hj (s % 876) e hr hc
    rw [hdm] at h
    by_cases h0 : c0 (s % 876) e = 0
    · left
      exact ⟨h0, by rw [h, if_pos h0]⟩
    · right
      left
      exact ⟨h0, hc, by rw [h, if_neg h0]⟩
  · right
    right
    have h8 : s / 876 = 8 := by omega
    have hl : 877 ≤ c0 (s % 876) e := by omega
    have h := codeG_last_launch (s % 876) e hr hl
    rw [show 876 * 8 + s % 876 = s by omega] at h
    exact ⟨h8, hl, h.1, h.2⟩

/-- Every face code is below `7889` (the codes `0 … 7888` of `Label = Fin 7888` plus blank). -/
theorem codeG_lt (s i : ℕ) : codeG s i < 7889 := by
  by_cases hs : s < 7884
  · rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc, h⟩ | ⟨-, -, -, h⟩
    · omega
    · have := c0_le (s % 876) i (Nat.mod_lt _ (by decide))
      omega
    · omega
  · by_cases hs' : s < 7886
    · have h := codeG_fan (s - 7884) i (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · have h0 : ([] : List (Option FupLab)).getD i none = none :=
        List.getD_eq_default _ _ (by simp)
      unfold codeG labG faceAt
      rw [stockRowsT_out s (by omega), h0]
      show 0 < 7889
      decide

theorem mem_bucketG (e u s : ℕ) : s ∈ bucketG e u ↔ s < 7886 ∧ codeG s e = u := by
  simp [bucketG]

theorem bucketG_sorted (e u : ℕ) : (bucketG e u).Pairwise (· < ·) := by
  unfold bucketG
  exact (List.pairwise_lt_range (n := _)).filter _

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

end Tile.Construction.Passes.Fup.G4Rows



end

-- source: Tile.Construction.Passes.Fup.G4Faces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_shift codeG_base bucketG bucketG_shift getD_of_lt tlab_occ enc0_lu_lt)

theorem templates0_eq : templates0 = allT.map faces := by
  unfold allT
  rw [List.map_append] <;> rfl

theorem len_s0e : (stationTiles .even false).length = 142 := by
  rw [stationTiles_length, stationL_length_even]

theorem len_s0o : (stationTiles .odd false).length = 146 := by
  rw [stationTiles_length, stationL_length_odd]

theorem tilesP_length_even : (tilesP .even).length = 433 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0e, stationBitDep_length_even, routeTiles_length]
    <;> omega

theorem tilesP_length_odd : (tilesP .odd).length = 443 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0o, stationBitDep_length_odd, routeTiles_length]
    <;> omega

theorem allT_length : allT.length = 876 := by
  unfold allT
  rw [List.length_append, tilesP_length_even, tilesP_length_odd] <;> omega

theorem tlab_eq (r i : ℕ) (hr : r < allT.length) : tlab r i = (faces allT[r]).getD i none := by
  unfold tlab
  have h' : r < (allT.map faces).length := by rw [List.length_map]; exact hr
  rw [templates0_eq, getD_of_lt (allT.map faces) [] r h', List.getElem_map]

theorem checkIdx_append (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (A B : List (PhysicalTile 3 FLab)),
      checkIdx P k (A ++ B) = (checkIdx P k A && checkIdx P (k + A.length) B)
  | k, [], B => by simp [checkIdx]
  | k, a :: A, B => by
      have e : k + (A.length + 1) = k + 1 + A.length := by omega
      simp only [List.cons_append, checkIdx, List.length_cons, e, checkIdx_append P (k + 1) A B,
        Bool.and_assoc]

theorem checkIdx_get (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (L : List (PhysicalTile 3 FLab)), checkIdx P k L = true →
      ∀ (m : ℕ) (h : m < L.length), P (k + m) L[m] = true
  | _, [], _, m, h => absurd h (by simp)
  | k, t :: ts, hc, 0, _ => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      simpa using hc.1
  | k, t :: ts, hc, m + 1, h => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      have := checkIdx_get P (k + 1) ts hc.2 m (by simpa using h)
      rw [show k + (m + 1) = k + 1 + m by omega]
      simpa using this

theorem okL_spec {k i : ℕ} {x : FLab} (h : okL k i x = true) (hl : isLaunch x = true) :
    i = 5 ∧ (k = 432 ∨ k = 875) := by
  unfold okL at h
  rw [hl] at h
  simpa using h

theorem idCk_e0 :
    checkIdx Q 0 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even false) =
        true := by
  decide +kernel

theorem idCk_e1 :
    checkIdx Q 142
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_eR :
    checkIdx Q 208 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .even) = true := by
  decide +kernel

theorem idCk_o0 :
    checkIdx Q 433 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd false) =
        true := by
  decide +kernel

theorem idCk_o1 :
    checkIdx Q 579
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_oR :
    checkIdx Q 651 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .odd) = true := by
  decide +kernel

theorem ck_e0 : checkIdx Q 0 (stationTiles .even false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e0

theorem ck_e1 : checkIdx Q 142 ((stationTiles .even true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e1

theorem ck_eR : checkIdx Q 208 (routeTiles .even) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_eR

theorem ck_o0 : checkIdx Q 433 (stationTiles .odd false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o0

theorem ck_o1 : checkIdx Q 579 ((stationTiles .odd true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o1

theorem ck_oR : checkIdx Q 651 (routeTiles .odd) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_oR

theorem ck_even : checkIdx Q 0 (tilesP .even) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_e0, ?_⟩, ?_⟩
  · rw [len_s0e]
    exact ck_e1
  · rw [List.length_append, len_s0e, stationBitDep_length_even]
    exact ck_eR

theorem ck_odd : checkIdx Q 433 (tilesP .odd) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_o0, ?_⟩, ?_⟩
  · rw [len_s0o]
    exact ck_o1
  · rw [List.length_append, len_s0o, stationBitDep_length_odd]
    exact ck_oR

theorem checkAll : checkIdx Q 0 allT = true := by
  unfold allT
  rw [checkIdx_append, Bool.and_eq_true]
  refine ⟨ck_even, ?_⟩
  rw [tilesP_length_even]
  exact ck_odd

theorem okFace_at (r i : ℕ) (hr : r < 876) (hi : i < 6) : okFace r i (tlab r i) = true := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hq := checkIdx_get Q 0 allT checkAll r hlen
  rw [Nat.zero_add] at hq
  rw [tlab_eq r i hlen]
  unfold Q at hq
  exact List.all_eq_true.mp hq i (List.mem_range.mpr hi)

/-- **A launch sits only on face `5` of the head's last tile** (templates `432`, `875`). -/
theorem launch_face (r i : ℕ) (hr : r < 876) (x : FLab) (ht : tlab r i = some x)
    (hl : isLaunch x = true) :
    i = 5 ∧ (r = 432 ∨ r = 875) := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hi : i < 6 := by
    by_cases hi6 : i < 6
    · exact hi6
    · rw [tlab_eq r i hlen, List.getD_eq_default _ _ (by show 6 ≤ i; omega)] at ht
      cases ht
  have h := okFace_at r i hr hi
  rw [ht] at h
  simp only [okFace, Bool.and_eq_true] at h
  exact okL_spec h.1 hl

/-- **The row condition of every pass-`0` face** (`PassDriverFupRowShift.rowShift_census` on the
encoded stock): the LU tile's `zm` face is the designed exception; the head's last `zp` face keeps
its receivers before the last pass. -/
theorem rowShiftG_census (j r : ℕ) (hr : r < 876) (hj : j ≤ 7 ∨ (j ≤ 8 ∧ r ≠ 432 ∧ r ≠ 875))
    (i : ℕ) :
    (i = 4 ∧ (r = 0 ∨ r = 433)) ∨ RowShiftG (876 * j) r i := by
  by_cases hex : i = 4 ∧ (r = 0 ∨ r = 433)
  · exact Or.inl hex
  right
  have hj9 : j < 9 := by omega
  unfold RowShiftG recvG
  rw [Nat.add_comm r (876 * j)]
  by_cases h0 : c0 r i = 0
  · have h1 : codeG (876 * j + r) i = 0 := by
      rw [codeG_shift j hj9 r i hr (Or.inr (by omega)), if_pos h0]
    have h2 : codeG r i = 0 := by rw [codeG_base r i hr, h0]
    rw [h1, h2]
    simp
  · have hju : j < 8 ∨ c0 r i ≤ 876 := by
      by_cases hl : 877 ≤ c0 r i
      · left
        rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, ht, -⟩
        · omega
        · omega
        · have := (launch_face r i hr _ ht rfl).2
          omega
      · right
        omega
    have hexc : ∀ r', r' < 876 → c0 r' (oppI i) ≠ c0 r i + 876 :=
      fun r' hr' heq => hex (handover r r' i hr hr' h0 heq)
    have hw : codeG (876 * j + r) i = c0 r i + 876 * j := by
      rw [codeG_shift j hj9 r i hr hju, if_neg h0]
    have hv := codeG_base r i hr
    rw [hw, hv, if_neg (show c0 r i + 876 * j ≠ 0 by omega), if_neg h0]
    exact bucketG_shift j r i (oppI i) hj9 hr h0 hju hexc

end Tile.Construction.Passes.Fup.G4Faces



end

-- source: Tile.Construction.Passes.Fup.StockBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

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

/-- Face codes are below `labelCount + 1`: the code range of the receiver buckets. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

theorem directionCodes_length (direction : Direction 3) :
    (directionCodes direction).length = stockCount := by
  unfold directionCodes
  rw [List.length_map, tileRows_length]

theorem directionCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    (directionCodes direction)[i]? = some (faceCode (inventoryTileAt i direction)) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold directionCodes
  rw [List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

/-- A receiver fibre from the bucket law alone: a row is in the bucket of a code exactly when its
face in the direction carries that code.  No Bool check of the buckets is involved. -/
theorem mem_rowBucketFiber_iff_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code)
    (port : GluePort Label) (tile : PhysicalTile) :
    tile ∈ rowBucketFiber inventoryTileAt faceCode buckets port ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp only [rowBucketFiber, List.mem_toFinset, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hc, hb⟩ := (hspec _ i).1 hi
    exact ⟨inventoryTileAt_mem i hc, faceCode_injective hb⟩
  · rintro ⟨htile, hport⟩
    obtain ⟨i, hi, rfl⟩ := (tileSet_inventory_iff _).1 htile
    exact ⟨i, (hspec _ i).2 ⟨hi, by rw [hport]⟩, rfl⟩

/-- The port graph of one direction from the bucket law of a bucket array. -/
theorem directionEntries_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code) :
    indexedDirectionEntries direction (rowBucketFiber inventoryTileAt faceCode buckets) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_iff_of_spec direction buckets hspec
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.RestrictPhysicalCore
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RestrictPhysicalCore

open Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RestrictCodeCore

theorem faceCode_decodePort (c : Nat) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

/-- Every stock row's codes are below `7889` (`Tile.Construction.Passes.Fup.G4Rows.codeG_lt`), so
each decodes and recovers; no row is evaluated. -/
theorem sourceRowsRecover_checked : sourceRowsRecoverB = true := by
  unfold sourceRowsRecoverB
  rw [List.all_eq_true]
  intro r hr
  rw [decide_eq_true_eq]
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hr
  have hs' : s < 7886 := by
    have hl : tileRows.length = 7886 := Tile.Construction.Passes.Fup.G4Rows.tileRowsG_length
    omega
  have h := Tile.Construction.Passes.Fup.G4Rows.tileRowsG_get? s hs'
  change tileRows[s]? = _ at h
  rw [List.getElem?_eq_getElem hs] at h
  rw [Option.some.inj h]
  show (⟨faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 0)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 1)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 2)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 3)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 4)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 5))⟩ : TileRow) = _
  simp only [faceCode_decodePort _ (Tile.Construction.Passes.Fup.G4Rows.codeG_lt s _)]

theorem sourceRowsRecover (r : TileRow) (hr : r ∈ tileRows) :
    codesOfPhysical r.toPhysical = r := by
  have h := List.all_eq_true.mp sourceRowsRecover_checked r hr
  exact of_decide_eq_true h

theorem nodup_of_map_nodup {α β : Type} (xs : List α) (f : α → β)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons] at h ⊢
      constructor
      · intro hx
        exact h.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · exact ih h.2

theorem physicalAnchor_toPhysical (r : TileRow) (hr : r ∈ tileRows) :
    physicalAnchor r.toPhysical = anchorCode r := by
  rw [physicalAnchor, sourceRowsRecover r hr]

theorem physicalRows_nodup
    (hanchors : (tileRows.map anchorCode).Nodup) :
    (tileRows.map TileRow.toPhysical).Nodup := by
  have hmap : (tileRows.map TileRow.toPhysical).map physicalAnchor =
      tileRows.map anchorCode := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro r hr
    exact physicalAnchor_toPhysical r hr
  have hphysical :
      ((tileRows.map TileRow.toPhysical).map physicalAnchor).Nodup := by
    rw [hmap]
    exact hanchors
  exact nodup_of_map_nodup _ _ hphysical

end Tile.Construction.Passes.Fup.RestrictPhysicalCore



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem directionRows_eq (d : Direction 3) :
    directionRows d = bucketsOf (directionCodes d).toArray (labelCount + 1) := by
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- **The bucket law of the receiver index.**  A row is in the bucket of a code in one direction
exactly when its face in that direction carries the code. -/
theorem mem_directionRows (d : Direction 3) (code i : Nat) :
    i ∈ indexBucket (directionRows d) code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i d) = code := by
  rw [directionRows_eq, mem_bucketsOf, List.getElem?_toArray]
  constructor
  · rintro ⟨-, hi⟩
    have hlt : i < stockCount := by
      have h := (List.getElem?_eq_some_iff.mp hi).1
      rwa [directionCodes_length] at h
    refine ⟨hlt, ?_⟩
    rw [directionCodes_get d i hlt] at hi
    exact Option.some.inj hi
  · rintro ⟨hlt, rfl⟩
    exact ⟨faceCode_lt _, directionCodes_get d i hlt⟩

/-- Every receiver bucket is strictly increasing. -/
theorem directionRows_sorted (d : Direction 3) (code : Nat) :
    (indexBucket (directionRows d) code).toList.Pairwise (· < ·) := by
  rw [directionRows_eq]
  exact indexBucket_bucketsOf_sorted _ _ _

theorem portDirectionEntries_eq (direction : Direction 3) :
    indexedDirectionEntries direction (fun port => portFiber (direction, port)) =
      expectedDirectionEntries direction := by
  have h := directionEntries_of_spec direction (directionRows direction)
    (mem_directionRows direction)
  have hf : (fun port => portFiber (direction, port)) =
      rowBucketFiber inventoryTileAt faceCode (directionRows direction) := by
    funext port
    rfl
  rw [hf]
  exact h

theorem mem_proposedEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ portIndex.proposedEntries ↔ tile ∈ portFiber (direction, port) := by
  unfold PortIndex.proposedEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨key, -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ht'
  · intro ht
    exact ⟨(direction, port), Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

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

/-- **The receiver index is exactly the port graph of the FUP stock.** -/
theorem portIndex_check : portIndex.checkB tileSet = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨⟨direction, port⟩, tile⟩
  have h := Finset.ext_iff.mp (portDirectionEntries_eq direction) ((direction, port), tile)
  rw [mem_indexedDirectionEntries, mem_expectedDirectionEntries] at h
  rw [mem_proposedEntries, PortIndex.mem_expectedPortEntries_iff]
  exact h

theorem portIndex_lookup (key : PortKey 3 Label) :
    portIndex.lookup key = portFiber key := by
  unfold PortIndex.lookup
  exact if_pos (show key ∈ portIndex.keys from Finset.mem_univ key)

theorem receivers_eq (S : System 3 Label) (hphysics : S.glue = physics)
    (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = indexedIncoming S portIndex tile out := by
  unfold receivers indexedIncoming
  rcases h : tile out with _ | label
  · rfl
  · have hpos : 0 < S.glue.strength label := by rw [hphysics]; exact Nat.one_pos
    show portFiber (out.opposite, some label) =
      if 0 < S.glue.strength label then portIndex.lookup (out.opposite, some label) else ∅
    rw [if_pos hpos, portIndex_lookup]

theorem receivers_indices (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = ((receiverIndices tile out).toList.map inventoryTileAt).toFinset := by
  unfold receivers receiverIndices
  rcases h : tile out with _ | label
  · simp
  · rfl

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem cellPos_nbr (c : Cell) (d : Direction 3) : nbr (cellPos c) d = cellPos (cellNbr c d) := by
  rcases d with ⟨axis, sign⟩
  funext i
  fin_cases axis <;> fin_cases i <;>
    simp [nbr, Position.translate_apply, Direction.step, Pi.single_apply, cellNbr, cellStep,
      cellPos, pos] <;> ring

theorem mem_cellPos_toFinset (occupied : List Cell) (c : Cell) :
    cellPos c ∈ (occupied.map cellPos).toFinset ↔ c ∈ occupied := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', heq⟩
    rwa [← cellPos_injective heq]
  · intro h
    exact ⟨c, h, rfl⟩

/-- **Soundness of the kernel route check**: it is the whole-stock receiver
certificate `RouteOK` of the decoded route with the decoded blockers. -/
theorem rawRouteCheck_sound (S : System 3 Label) (hphysics : S.glue = physics)
    (route : List Entry) (occupied : List Cell)
    (h : rawRouteCheck occupied route = true) :
    RouteOK S portIndex (occupied.map cellPos).toFinset (route.map decodeEntry) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hstep, hfree⟩, hrecv⟩, hall⟩, hrest⟩ := h
      simp only [List.map_cons, RouteOK]
      refine ⟨⟨cellDir current.cell next.cell, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show nbr (cellPos current.cell) _ = cellPos next.cell
        rw [cellPos_nbr, hstep]
      · show cellPos next.cell ∉ (occupied.map cellPos).toFinset
        rw [mem_cellPos_toFinset]
        exact hfree
      · show indexedIncoming S portIndex (inventoryTileAt current.row) _ =
          {inventoryTileAt next.row}
        rw [← receivers_eq S hphysics, receivers_indices, hrecv]
        simp
      · intro d hd
        have hh := List.all_eq_true.mp hall d (mem_directions d)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
        rcases hh with (hh | hh) | hh
        · exact absurd hh hd
        · left
          show nbr (cellPos current.cell) d ∈ _
          rw [cellPos_nbr, mem_cellPos_toFinset]
          exact hh
        · right
          show indexedIncoming S portIndex (inventoryTileAt current.row) d = ∅
          rw [← receivers_eq S hphysics, receivers_indices, hh]
          simp
      · have hnext := ih (current.cell :: occupied) hrest
        simp only [List.map_cons, List.toFinset_cons] at hnext
        exact hnext

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.TypedRows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.G4Rows (portCode luLab)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.G4Length (stationBitDep_length_even stationBitDep_length_odd templates0_length)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT templates0_eq len_s0e len_s0o tilesP_length_even)

open Tile.Construction.Passes.Fup.G4Anchor (keyT rk afdC)

open Tile.Construction.Passes.Fup.TypedTables (rowOf rowOf_lt rowOf_link entOf stationT firstT segT headT stationT_link firstT_link segT_link headT_link stationT_mem route_mem)

theorem s0e_lt (i : ℕ) (h : i < 142) :
    (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep)[i]? =
      (stationTiles .even false)[i]? :=
  List.getElem?_append_left (by rw [len_s0e]; exact h)

theorem s0o_lt (i : ℕ) (h : i < 146) :
    (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep)[i]? =
      (stationTiles .odd false)[i]? :=
  List.getElem?_append_left (by rw [len_s0o]; exact h)

theorem allT_even (i : ℕ) (h : i < 433) : allT[i]? = (tilesP .even)[i]? :=
  List.getElem?_append_left (by rw [tilesP_length_even]; exact h)

theorem allT_odd (i : ℕ) : allT[433 + i]? = (tilesP .odd)[i]? := by
  unfold allT
  rw [List.getElem?_append_right (by rw [tilesP_length_even]; exact Nat.le_add_right 433 i),
    tilesP_length_even, Nat.add_sub_cancel_left]

/-- `allT` at an odd offset, with the index given as an equation (no numeral is unfolded). -/
theorem allT_odd' (i k : ℕ) (h : k = 433 + i) : allT[k]? = (tilesP .odd)[i]? := by
  subst h
  exact allT_odd i

theorem tilesP_station0 (p : Parity) (i : ℕ)
    (h : i < (stationTiles p false ++ (stationTiles p true).filter tileBitDep).length) :
    (tilesP p)[i]? = (stationTiles p false ++ (stationTiles p true).filter tileBitDep)[i]? :=
  List.getElem?_append_left h

theorem len_e01 : (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep).length =
    208 := by
  rw [List.length_append, len_s0e, stationBitDep_length_even]

theorem len_o01 : (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep).length =
    218 := by
  rw [List.length_append, len_s0o, stationBitDep_length_odd]

theorem allT_launch : ∀ p : Parity, allT[launchIdx p]? = (stationTiles p false)[0]?
  | .even => by
    show allT[0]? = _
    rw [allT_even 0 (by decide),
      tilesP_station0 .even 0 (by rw [len_e01]; decide), s0e_lt 0 (by decide)]
  | .odd => by
    show allT[433]? = _
    rw [allT_odd' 0 433 (by omega),
      tilesP_station0 .odd 0 (by rw [len_o01]; decide), s0o_lt 0 (by decide)]

theorem row_lt_of_get {r : ℕ} {x : List (Option FLab)} (h : templates0[r]? = some x) : r < 876 := by
  rw [← templates0_length]
  refine Nat.lt_of_not_le fun hc => ?_
  rw [List.getElem?_eq_none hc] at h
  cases h

theorem stationT_row_lt (p : Parity) (b : Bool) : ∀ e ∈ stationT p b, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := stationT_link p b e he
  exact row_lt_of_get h

theorem firstT_row_lt (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := firstT_link p e he
  exact row_lt_of_get h

theorem segT_row_lt (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := segT_link p east e he
  exact row_lt_of_get h

theorem headT_row_lt (p : Parity) : ∀ e ∈ headT p, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := headT_link p e he
  exact row_lt_of_get h

theorem rowOf_faces {t u : PhysicalTile 3 FLab} {k : ℕ} (hmem : faces t ∈ templates0)
    (h : rowOf t = k) (hu : allT[k]? = some u) : faces u = faces t := by
  have h1 := rowOf_link t hmem
  rw [h, templates0_eq, List.getElem?_map, hu] at h1
  exact Option.some.inj h1

theorem rowOf_ne_of {t u : PhysicalTile 3 FLab} {k i : ℕ} (hmem : faces t ∈ templates0)
    (hu : allT[k]? = some u) (hne : (faces t).getD i none ≠ (faces u).getD i none) : rowOf t ≠ k :=
  fun h => hne (by rw [rowOf_faces hmem h hu])

theorem allT_route (p : Parity) (i : ℕ) (hi : i < 225) : allT[resetIdx p + i]? =
    (routeTiles p)[i]? := by
  cases p
  · show allT[208 + i]? = _
    rw [allT_even (208 + i) (by omega)]
    unfold tilesP
    rw [List.getElem?_append_right (by rw [len_e01]; omega), len_e01, Nat.add_sub_cancel_left]
  · rw [show resetIdx .odd + i = 433 + (218 + i) by show 651 + i = 433 + (218 + i); omega, allT_odd]
    unfold tilesP
    rw [List.getElem?_append_right (by rw [len_o01]; omega), len_o01, Nat.add_sub_cancel_left]

theorem faceB_spec {i : ℕ} {f : FLab → Bool} {o : Option (PhysicalTile 3 FLab)}
    (h : faceB i f o = true) :
    ∃ u, o = some u ∧ ∃ x, (faces u).getD i none = some x ∧ f x = true := by
  match o, h with
  | some u, h =>
    refine ⟨u, rfl, ?_⟩
    cases hx : (faces u).getD i none with
    | none => simp only [faceB, hx, Bool.false_eq_true] at h
    | some x =>
      simp only [faceB, hx] at h
      exact ⟨x, rfl, h⟩
  | none, h => cases h

theorem lastCk (p : Parity) : faceB 5 isLaunch (routeTiles p)[224]? = true := by
  cases p <;> decide +kernel

theorem launchCkLU (p : Parity) : faceB 4 isLUd (stationTiles p false)[0]? = true := by
  cases p <;> decide +kernel

theorem isLaunch_rtL (p : Parity) (l : LR) (hl : l ≠ .launch) : isLaunch (rtL p l) = false := by
  unfold rtL
  split
  · rfl
  · cases l <;> first | rfl | exact absurd rfl hl

theorem rtL_ne_lu (p : Parity) (l : LR) : isLUd (rtL p l) = false := by
  have hlo : isLoLab (rtL p l) = false := by
    unfold rtL
    split
    · rfl
    · rfl
  have hne : ∀ q : Parity, rtL p l ≠ luLab q := fun q h => by
    have h' := congrArg isLoLab h
    rw [hlo] at h'
    cases h'
  unfold isLUd
  rw [decide_eq_false (hne .even), decide_eq_false (hne .odd)]
  rfl

theorem noLaunch_TR : noLaunchB TR = true := by decide +kernel

theorem noLaunch_LoR (east : Bool) : noLaunchB (LoR east) = true := by cases east <;> decide +kernel

theorem noLaunch_WR : noLaunchB WR = true := by decide +kernel

theorem noLaunch_HR : noLaunchB HR.dropLast = true := by decide +kernel

theorem noLaunch_of {l : List MoveR} (h : noLaunchB l = true) {m : MoveR} (hm : m ∈ l) :
    m.2 zp ≠ some LR.launch :=
  of_decide_eq_true (List.all_eq_true.mp h m hm)

/-- A launch template's `zp` face is not that of a tile without launch labels. -/
theorem rowOf_ne_last {t : PhysicalTile 3 FLab} (p : Parity) (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 5 none = some y → isLaunch y = false) : rowOf t ≠ lastIdx p := by
  obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (lastCk p)
  rw [← allT_route p 224 (by decide)] at hu
  refine rowOf_ne_of (i := 5) hmem hu ?_
  rw [hx]
  intro h
  rw [ht x h] at hl
  cases hl

theorem rowOf_ne_launch {t : PhysicalTile 3 FLab} (p : Parity) (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 4 none = some y → isLUd y = false) : rowOf t ≠ launchIdx p := by
  obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (launchCkLU p)
  rw [← allT_launch p] at hu
  refine rowOf_ne_of (i := 4) hmem hu ?_
  rw [hx]
  intro h
  rw [ht x h] at hl
  cases hl

theorem st_noLaunch (p : Parity) (b : Bool) (t' : PhysicalTile 3
    Tile.Construction.Passes.Lift.Lift1J.LL) :
    ∀ y, (faces (relabel (stL p b) t')).getD 5 none = some y → isLaunch y = false := by
  intro y hy
  change (t' zp).map (stL p b) = some y at hy
  cases hl : t' zp with
  | none => rw [hl] at hy; cases hy
  | some l => rw [hl] at hy; cases hy; rfl

theorem rt_noLaunch (p : Parity) (m : MoveR) (hm : m.2 zp ≠ some LR.launch) :
    ∀ y, (faces (relabel (rtL p) m.2)).getD 5 none = some y → isLaunch y = false := by
  intro y hy
  change (m.2 zp).map (rtL p) = some y at hy
  cases hl : m.2 zp with
  | none => rw [hl] at hy; cases hy
  | some l =>
    rw [hl] at hy
    cases hy
    exact isLaunch_rtL p l fun h => hm (by rw [hl, h])

theorem rt_noLU (p : Parity) (t' : PhysicalTile 3 LR) :
    ∀ y, (faces (relabel (rtL p) t')).getD 4 none = some y → isLUd y = false := by
  intro y hy
  change (t' zm).map (rtL p) = some y at hy
  cases hl : t' zm with
  | none => rw [hl] at hy; cases hy
  | some l => rw [hl] at hy; cases hy; exact rtL_ne_lu p l

/-- Both launch rows, for a tile without launch labels on `zp`. -/
theorem rowOf_ne_lasts {t : PhysicalTile 3 FLab} (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 5 none = some y → isLaunch y = false) :
    rowOf t ≠ 432 ∧ rowOf t ≠ 875 :=
  ⟨rowOf_ne_last .even hmem ht, rowOf_ne_last .odd hmem ht⟩

theorem stationT_row_ne (p : Parity) (b : Bool) :
    ∀ e ∈ stationT p b, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  obtain ⟨m, hm, rfl, _⟩ := stationT_link p b e he
  exact rowOf_ne_lasts (stationT_mem p b m hm) (st_noLaunch p b m.2)

theorem route_mem_TR (p : Parity) {m : MoveR} (hm : m ∈ TR) : faces (relabel (rtL p) m.2) ∈
    templates0 :=
  route_mem p m (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hm))))

theorem route_mem_seg (p : Parity) (east : Bool) {m : MoveR} (hm : m ∈ LoR east ++ WR) :
    faces (relabel (rtL p) m.2) ∈ templates0 :=
  route_mem p m (by
    simp only [List.mem_append] at hm ⊢
    cases east <;> rcases hm with hm | hm <;> simp [hm])

theorem route_mem_HR (p : Parity) {m : MoveR} (hm : m ∈ HR) : faces (relabel (rtL p) m.2) ∈
    templates0 :=
  route_mem p m (by simp only [List.mem_append]; exact Or.inr hm)

theorem firstT_row_ne (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact rowOf_ne_lasts (route_mem_TR p hm) (rt_noLaunch p m (noLaunch_of noLaunch_TR hm))

theorem segT_row_ne (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠
    875 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have hn : m.2 zp ≠ some LR.launch := by
    rcases List.mem_append.mp hm with h | h
    · exact noLaunch_of (noLaunch_LoR east) h
    · exact noLaunch_of noLaunch_WR h
  exact rowOf_ne_lasts (route_mem_seg p east hm) (rt_noLaunch p m hn)

theorem mem_dropLast_map {α β : Type} (f : α → β) :
    ∀ (l : List α) {b : β}, b ∈ (l.map f).dropLast → ∃ a ∈ l.dropLast, f a = b
  | [], b, h => by
    change b ∈ [] at h
    cases h
  | [_], b, h => by
    change b ∈ [] at h
    cases h
  | a :: a' :: l, b, h => by
    change b ∈ f a :: ((a' :: l).map f).dropLast at h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨a, ?_, rfl⟩
      show a ∈ a :: (a' :: l).dropLast
      exact List.mem_cons.mpr (Or.inl rfl)
    · obtain ⟨c, hc, rfl⟩ := mem_dropLast_map f (a' :: l) h
      refine ⟨c, ?_, rfl⟩
      show c ∈ a :: (a' :: l).dropLast
      exact List.mem_cons_of_mem _ hc

theorem headT_dropLast_row_ne (p : Parity) :
    ∀ e ∈ (headT p).dropLast, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  unfold headT at he
  obtain ⟨m, hm, rfl⟩ := mem_dropLast_map _ HR he
  exact rowOf_ne_lasts (route_mem_HR p (List.dropLast_subset _ hm))
    (rt_noLaunch p m (noLaunch_of noLaunch_HR hm))

/-- No route tile sits at an LU row. -/
theorem route_row_ne_lu (p : Parity) (m : MoveR) (hmem : faces (relabel (rtL p) m.2) ∈ templates0) :
    rowOf (relabel (rtL p) m.2) ≠ 0 ∧ rowOf (relabel (rtL p) m.2) ≠ 433 :=
  ⟨rowOf_ne_launch .even hmem (rt_noLU p m.2), rowOf_ne_launch .odd hmem (rt_noLU p m.2)⟩

theorem firstT_row_ne_lu (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠ 433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_TR p hm)

theorem segT_row_ne_lu (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠
    433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_seg p east hm)

theorem headT_row_ne_lu (p : Parity) : ∀ e ∈ headT p, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠ 433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_HR p hm)

theorem luPos_all (p : Parity) (b : Bool) : luPosB p b = true := by
  cases p <;> cases b <;> decide +kernel

/-- A station entry at an LU row is the launch tile `(-1,1,1)`. -/
theorem stationT_lu_cell (p : Parity) (b : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ stationT p b)
    (hr : e.2.2.2 = 0 ∨ e.2.2.2 = 433) : e.1 = -1 ∧ e.2.1 = 1 ∧ e.2.2.1 = 1 := by
  obtain ⟨m, hm, rfl, _⟩ := stationT_link p b e he
  have hmem := stationT_mem p b m hm
  -- the tile's `zm` face is the LU input of the template at its row
  have hlu : ∃ y, (faces (relabel (stL p b) m.2)).getD 4 none = some y ∧ isLUd y = true := by
    have key : ∀ q : Parity, rowOf (relabel (stL p b) m.2) = launchIdx q →
        ∃ y, (faces (relabel (stL p b) m.2)).getD 4 none = some y ∧ isLUd y = true := by
      intro q hq
      obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (launchCkLU q)
      rw [← allT_launch q] at hu
      rw [← rowOf_faces hmem hq hu]
      exact ⟨x, hx, hl⟩
    rcases hr with h | h
    · exact key .even h
    · exact key .odd h
  obtain ⟨y, hy, hl⟩ := hlu
  change (m.2 zm).map (stL p b) = some y at hy
  have hc := List.all_eq_true.mp (luPos_all p b) m hm
  cases hz : m.2 zm with
  | none => rw [hz] at hy; cases hy
  | some l =>
    rw [hz] at hy
    cases hy
    rw [hz] at hc
    simp only [hl, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
    refine ⟨?_, hc.2.1, hc.2.2⟩
    show m.1 0 + 0 = -1
    rw [Int.add_zero]
    exact hc.1

end Tile.Construction.Passes.Fup.TypedRows



end

-- source: Tile.Construction.Passes.Fup.Restrict
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Restrict

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated (tileRows tileSet stockCount TileRow)

/-- The excluded rows are FAN's two typed launch rows (the stock is the FUP rows, then these
two). -/
theorem excludedRows_eq : excludedRows =
    [Tile.Construction.Passes.Fup.G4Rows.encodeRow
        (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .even),
      Tile.Construction.Passes.Fup.G4Rows.encodeRow
          (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .odd)] := by
  unfold excludedRows
  change (Tile.Construction.Passes.Fup.G4Rows.stockRowsT.map
      Tile.Construction.Passes.Fup.G4Rows.encodeRow).drop 7884 = _
  first
    | rw [List.drop_map]
    | rw [← List.map_drop]
  rw [Tile.Construction.Passes.Fup.G4Rows.stockRowsT_def,
    List.drop_left' Tile.Construction.Passes.Fup.G4Rows.fupRows_length] <;> rfl

theorem excludedTiles_card : excludedTiles.card = 2 := by
  unfold excludedTiles
  rw [excludedRows_eq]
  decide +kernel

theorem fupFamily_eq : fupFamily = Tile.Construction.Family.Family.ofFinset fupRestricted := by
  unfold fupFamily
  rfl

end Tile.Construction.Passes.Fup.Restrict



end

-- source: Tile.Construction.Probe.SeamRepairTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport



end

-- source: Tile.Construction.Passes.Fup.Tables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Tables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

theorem shiftEntries_zero : ∀ l : List Entry, shiftEntries 0 l = l
  | [] => rfl
  | e :: l => congrArg (e :: ·) (shiftEntries_zero l)

theorem shiftEntries_eq_map (n : ℕ) (l : List Entry) :
    shiftEntries n l = l.map (shiftEntry n) := (rfl)

theorem head?_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).head? = l.head?.map (shiftEntry n) := by
  rw [shiftEntries_eq_map, List.head?_map]

end Tile.Construction.Passes.Fup.Tables



end

-- source: Tile.Construction.Passes.Fup.RouteTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

theorem segEastRaw_shift (j : Fin 9) (p : Bool) :
    segEastRaw j p = shiftEntries (876 * j.val) (segEastRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem segWestRaw_shift (j : Fin 9) (p : Bool) :
    segWestRaw j p = shiftEntries (876 * j.val) (segWestRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem headRaw_shift (j : Fin 9) (p : Bool) :
    headRaw j p = shiftEntries (876 * j.val) (headRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem shiftEntries_map_shiftX (n : ℕ) (dx : ℤ) (l : List Entry) :
    (shiftEntries n l).map (shiftX dx) = shiftEntries n (l.map (shiftX dx)) := by
  rw [shiftEntries_eq_map, shiftEntries_eq_map, List.map_map, List.map_map]
  rfl

theorem segTable_shift (j : Fin 9) (p east : Bool) :
    segTable j p east = shiftEntries (876 * j.val) (segTable 0 p east) := by
  cases east
  · show (segWestRaw j p).map (shiftX 31) = shiftEntries _ ((segWestRaw 0 p).map (shiftX 31))
    rw [segWestRaw_shift j p, shiftEntries_map_shiftX]
  · show (segEastRaw j p).map (shiftX 31) = shiftEntries _ ((segEastRaw 0 p).map (shiftX 31))
    rw [segEastRaw_shift j p, shiftEntries_map_shiftX]

theorem headTable_shift (j : Fin 9) (p : Bool) :
    headTable j p = shiftEntries (876 * j.val) (headTable 0 p) := by
  unfold headTable
  rw [headRaw_shift j p, shiftEntries_map_shiftX]

theorem headD_row_shift (n : ℕ) : ∀ l : List Entry, l ≠ [] →
    ((shiftEntries n l).headD (0, 0, 0, 0)).row = (l.headD (0, 0, 0, 0)).row + n
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem ne_nil_of_isEmpty {l : List Entry} (h : l.isEmpty = false) : l ≠ [] := by
  rintro rfl
  cases h

/-- Only the spine of the piece is read (no row). -/
theorem segTable_ne_nil (p east : Bool) : segTable 0 p east ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> cases east <;> decide +kernel

theorem headTable_zero_ne_nil (p : Bool) : headTable 0 p ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> decide +kernel

theorem segRow_shift (j : Fin 9) (p east : Bool) :
    segRow j p east = segRow 0 p east + 876 * j.val := by
  unfold segRow
  rw [segTable_shift j p east]
  exact headD_row_shift _ _ (segTable_ne_nil p east)

theorem headRow_shift (j : Fin 9) (p : Bool) :
    headRow j p = headRow 0 p + 876 * j.val := by
  unfold headRow
  rw [headTable_shift j p]
  exact headD_row_shift _ _ (headTable_zero_ne_nil p)

/-- A list's head is its head cell with its own row. -/
theorem head?_of_cell {l : List Entry} {c : ℤ × ℤ × ℤ} (h : l.head?.map Entry.cell = some c) :
    l.head? = some (c.1, c.2.1, c.2.2, (l.headD (0, 0, 0, 0)).row) := by
  cases l with
  | nil => cases h
  | cons e l =>
    have h' : e.cell = c := Option.some.inj h
    subst h'
    rfl

theorem segTable_head_cell_one : ∀ (p east : Bool),
    (segTable 0 p east).head?.map Entry.cell = some ((31 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  decide +kernel

theorem segTable_head_one (p east : Bool) :
    (segTable 0 p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p east) :=
  head?_of_cell (segTable_head_cell_one p east)

theorem segTable_head : ∀ (j : Fin 9) (p east : Bool),
    (segTable j p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p east) := by
  intro j p east
  rw [segTable_shift j p east, head?_shiftEntries, segTable_head_one p east, segRow_shift j p east]
  rfl

end Tile.Construction.Passes.Fup.RouteTables



end

-- source: Tile.Construction.Passes.Fup.RouteShiftBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.TypedRows (stationT_row_lt firstT_row_lt segT_row_lt headT_row_lt stationT_row_ne firstT_row_ne segT_row_ne headT_dropLast_row_ne mem_dropLast_map)

theorem rawRouteCheck_eq : ∀ (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = rawRouteCheckG stockR occupied route
  | _, [] => rfl
  | _, [_] => rfl
  | occupied, current :: next :: rest => by
      simp only [rawRouteCheck, rawRouteCheckG]
      rw [rawRouteCheck_eq (current.cell :: occupied) (next :: rest)]
      rfl

theorem list_map_add_inj (n : ℕ) : ∀ {a b : List ℕ}, a.map (· + n) = b.map (· + n) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Nat.add_right_cancel h.1, list_map_add_inj n h.2]

theorem map_add_inj (n : ℕ) {a b : Array ℕ} (h : a.map (· + n) = b.map (· + n)) : a = b := by
  apply Array.toList_inj.mp
  have h' := congrArg Array.toList h
  simp only [Array.toList_map] at h'
  exact list_map_add_inj n h'

theorem map_add_singleton (n k : ℕ) : (#[k] : Array ℕ).map (· + n) = #[k + n] := by simp

theorem map_add_empty (n : ℕ) : (#[] : Array ℕ).map (· + n) = #[] := by simp

theorem decide_map_add_singleton (n k : ℕ) (a : Array ℕ) :
    decide (a.map (· + n) = #[k + n]) = decide (a = #[k]) :=
  decide_eq_decide.mpr ⟨fun h => map_add_inj n (by rw [h, map_add_singleton]),
    fun h => by rw [h, map_add_singleton]⟩

theorem decide_map_add_empty (n : ℕ) (a : Array ℕ) :
    decide (a.map (· + n) = #[]) = decide (a = #[]) :=
  decide_eq_decide.mpr ⟨fun h => map_add_inj n (by rw [h, map_add_empty]),
    fun h => by rw [h, map_add_empty]⟩

theorem ShiftOKG.mono {R : ℕ → Direction 3 → Array ℕ} {n : ℕ} {occ occ' : List Cell}
    {e : Entry}
    (hs : ∀ c ∈ occ, c ∈ occ') (h : ShiftOKG R n occ e) : ShiftOKG R n occ' e :=
  fun d => (h d).imp (hs _) id

theorem step_shiftG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell)
    (c x c' x' : Entry) (hc : c'.cell = c.cell) (hcr : c'.row = c.row + n)
    (hx : x'.cell = x.cell) (hxr : x'.row = x.row + n) (h : ShiftOKG R n occupied c) :
    (decide (cellNbr c'.cell (cellDir c'.cell x'.cell) = x'.cell) &&
      decide (x'.cell ∉ occupied) &&
      decide (R c'.row (cellDir c'.cell x'.cell) = #[x'.row])) =
    (decide (cellNbr c.cell (cellDir c.cell x.cell) = x.cell) &&
      decide (x.cell ∉ occupied) &&
      decide (R c.row (cellDir c.cell x.cell) = #[x.row])) := by
  rw [hc, hcr, hx, hxr]
  rcases h (cellDir c.cell x.cell) with h | h
  · by_cases hn : cellNbr c.cell (cellDir c.cell x.cell) = x.cell
    · have hm : x.cell ∈ occupied := hn ▸ h
      simp only [hm, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and]
    · simp only [hn, decide_false, Bool.false_and]
  · rw [h, decide_map_add_singleton]

theorem faces_shiftG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell)
    (c c' : Entry) (dir : Direction 3) (hcell : c'.cell = c.cell) (hrow : c'.row = c.row + n)
    (h : ShiftOKG R n occupied c) :
    ((directions 3).all fun d => decide (d = dir) || decide (cellNbr c'.cell d ∈ occupied) ||
        decide (R c'.row d = #[])) =
    ((directions 3).all fun d => decide (d = dir) || decide (cellNbr c.cell d ∈ occupied) ||
        decide (R c.row d = #[])) := by
  rw [hcell, hrow]
  refine congrArg (List.all (directions 3)) (funext fun d => ?_)
  rcases h d with h | h
  · simp only [decide_eq_true h, Bool.or_true, Bool.true_or]
  · rw [h, decide_map_add_empty]

/-- **Route checks transport along a row shift.**  Shifting every stock row of a route by
`n` keeps its cells, so the check of the shifted route reads the same cells and, at every
tile but the last, the receivers shifted by `n` on the faces it reads. -/
theorem rawRouteCheckG_shiftEntries (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) :
    ∀ (occupied : List Cell) (route : List Entry),
    (∀ e ∈ route.dropLast, ShiftOKG R n occupied e) →
    rawRouteCheckG R occupied (shiftEntries n route) = rawRouteCheckG R occupied route
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | occupied, current :: next :: rest, h => by
      have hc : ShiftOKG R n occupied current := h current (by simp)
      have hr : ∀ e ∈ (next :: rest).dropLast, ShiftOKG R n (current.cell :: occupied) e :=
        fun e he => (h e (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ he)).mono
          (fun _ hm => List.mem_cons_of_mem _ hm)
      have ih := rawRouteCheckG_shiftEntries R n (current.cell :: occupied) (next :: rest) hr
      change rawRouteCheckG R occupied
        (shiftEntry n current :: shiftEntry n next :: shiftEntries n rest) = _
      simp only [rawRouteCheckG]
      rw [step_shiftG R n occupied current next (shiftEntry n current) (shiftEntry n next)
          rfl rfl rfl rfl hc,
        faces_shiftG R n occupied current (shiftEntry n current) _ rfl rfl hc, ← ih]
      rfl

/-- A route that ends in an exit, shifted. -/
theorem rawRouteCheck_shift_append (n : ℕ) (occupied : List Cell) (t : List Entry) (x : Entry)
    (h : ∀ e ∈ t, ShiftOK n occupied e) (h0 : rawRouteCheck occupied (t ++ [x]) = true) :
    rawRouteCheck occupied (shiftEntries n t ++ [shiftEntry n x]) = true := by
  have hs : shiftEntries n t ++ [shiftEntry n x] = shiftEntries n (t ++ [x]) := by
    simp only [shiftEntries, List.map_append, List.map_cons, List.map_nil]
  rw [rawRouteCheck_eq] at h0 ⊢
  rw [hs, rawRouteCheckG_shiftEntries stockR n occupied (t ++ [x])
    (by rw [List.dropLast_concat]; exact h), h0]

theorem segExit_shift (j : Fin 9) (p final : Bool) :
    segExit j p final = shiftEntry (876 * j.val) (segExit 0 p final) := by
  cases final
  · change ((-1 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p false) =
      ((-1 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p false + 876 * j.val)
    rw [segRow_shift]
  · change ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow j p) =
      ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p + 876 * j.val)
    rw [headRow_shift]

/-- A fact about every body entry, from the four families (rows are kept by the `x` shifts). -/
theorem bodyEntries_forall {P : Entry → Prop}
    (hst : ∀ p b : Bool, ∀ e ∈ stationTable 0 p b, P e)
    (hseg : ∀ p east : Bool, ∀ e ∈ segTable 0 p east, P e)
    (hpre : ∀ p : Bool, ∀ e ∈ prefixTable 0 p, P e)
    (hhd : ∀ p : Bool, ∀ e ∈ headBody 0 p, P e) : ∀ e ∈ bodyEntries, P e := by
  have app : ∀ l₁ l₂ : List Entry, (∀ e ∈ l₁, P e) → (∀ e ∈ l₂, P e) → ∀ e ∈ l₁ ++ l₂, P e :=
    fun _ _ h₁ h₂ e he => (List.mem_append.mp he).elim (h₁ e) (h₂ e)
  unfold bodyEntries
  exact (app _ _ (app _ _ (app _ _ (app _ _ (app _ _
      (app _ _ (app _ _ (app _ _ (app _ _ (app _ _ (app _ _ (hst false false) (hst false true))
      (hseg false true)) (hseg false false)) (hpre false)) (hhd false)) (hst true false))
      (hst true true)) (hseg true true)) (hseg true false)) (hpre true)) (hhd true))

/-- Every body row is a template row (`Tile.Construction.Passes.Fup.TypedRows`: each entry is linked
to its template), so below `876`. -/
theorem bodyEntries_row_lt : ∀ e ∈ bodyEntries, e.row < 876 := by
  refine bodyEntries_forall ?_ ?_ ?_ ?_
  · intro p b e he
    cases p <;> cases b
    · exact stationT_row_lt .even false e he
    · exact stationT_row_lt .even true e he
    · exact stationT_row_lt .odd false e he
    · exact stationT_row_lt .odd true e he
  · intro p east e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_lt .even false e' he'
    · exact segT_row_lt .even true e' he'
    · exact segT_row_lt .odd false e' he'
    · exact segT_row_lt .odd true e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_lt .even e' he'
    · exact firstT_row_lt .odd e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.dropLast_subset _ he)
    cases p
    · exact headT_row_lt .even e' he'
    · exact headT_row_lt .odd e' he'

/-- No body entry sits at a launch row (`432`, `875`: the head's last tile, the only template with
a launch label). -/
theorem bodyEntries_row_ne : ∀ e ∈ bodyEntries, e.row ≠ 432 ∧ e.row ≠ 875 := by
  refine bodyEntries_forall ?_ ?_ ?_ ?_
  · intro p b e he
    cases p <;> cases b
    · exact stationT_row_ne .even false e he
    · exact stationT_row_ne .even true e he
    · exact stationT_row_ne .odd false e he
    · exact stationT_row_ne .odd true e he
  · intro p east e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_ne .even false e' he'
    · exact segT_row_ne .even true e' he'
    · exact segT_row_ne .odd false e' he'
    · exact segT_row_ne .odd true e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_ne .even e' he'
    · exact firstT_row_ne .odd e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := mem_dropLast_map (shiftX (-1)) (headRaw 0 p) he
    cases p
    · exact headT_dropLast_row_ne .even e' he'
    · exact headT_dropLast_row_ne .odd e' he'

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.StockCodes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

theorem stockR_fcode (s : ℕ) (d : Direction 3) :
    stockR s d = if fcode s d = 0 then #[] else
      indexBucket (directionRows d.opposite) (fcode s d) := by
  unfold stockR receiverIndices fcode
  rcases h : inventoryTileAt s d with _ | l <;> simp [faceCode]

/-- The bucket law of the computed receiver buckets
(`Tile.Construction.Passes.Fup.Stock.mem_directionRows`). -/
theorem mem_bucket (e : Direction 3) (u s : ℕ) :
    s ∈ (indexBucket (directionRows e) u).toList ↔ s < stockCount ∧ fcode s e = u := by
  rw [Array.mem_toList_iff]
  exact mem_directionRows e u s

/-- Every computed receiver bucket is increasing
(`Tile.Construction.Passes.Fup.Stock.directionRows_sorted`). -/
theorem bucket_inc (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList.Pairwise (· < ·) :=
  directionRows_sorted e u

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.StockG
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StockG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Fup.G4Rows (codeG labG faceAt portCode codeG_lt stockRowsT_out tileRowsG tileRowsG_get? tileRowsG_length bucketG mem_bucketG bucketG_sorted)

open Tile.Construction.Passes.Fup.G4Faces (oppI recvG RowShiftG rowShiftG_census)

theorem faceCode_decodePort (c : ℕ) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

theorem codeG_out (s i : ℕ) (hs : 7886 ≤ s) : codeG s i = 0 := by
  unfold codeG labG
  rw [stockRowsT_out s hs]
  cases i <;> rfl

/-- **The stock code of row `s` on `d` is the generator's code.** -/
theorem fcode_eq_codeG (s : ℕ) (d : Direction 3) : fcode s d = codeG s (idx d) := by
  unfold fcode inventoryTileAt tileRowArray
  rw [List.getElem?_toArray]
  by_cases hs : s < 7886
  · rw [tileRows, tileRowsG_get? s hs, Option.getD_some]
    unfold TileRow.toPhysical mk idx
    try dsimp only
    split_ifs <;> exact faceCode_decodePort _ (codeG_lt _ _)
  · rw [List.getElem?_eq_none (by rw [tileRows, tileRowsG_length]; omega),
      Option.getD_none, codeG_out s _ (by omega)]
    unfold TileRow.toPhysical mk blankTileRow
    try dsimp only
    split_ifs <;> rfl

theorem oppI_idx : ∀ d : Direction 3, oppI (idx d) = idx d.opposite := by decide

theorem idx_four : ∀ d : Direction 3, idx d = 4 → d = zm := by decide

/-- **The receivers of a face are the generator bucket.** -/
theorem stockR_toList (s : ℕ) (d : Direction 3) : (stockR s d).toList = recvG s (idx d) := by
  rw [stockR_fcode, fcode_eq_codeG]
  unfold recvG
  by_cases h : codeG s (idx d) = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    apply eq_of_mem_iff (bucket_inc _ _) (bucketG_sorted _ _)
    intro x
    rw [mem_bucket, mem_bucketG, fcode_eq_codeG, oppI_idx]

/-- `RowShiftG` on the face index is the stock's `RowShiftDir`. -/
theorem rowShiftDir_of_G (n r : ℕ) (d : Direction 3) (h : RowShiftG n r (idx d)) :
    RowShiftDir n r d := by
  unfold RowShiftDir
  apply Array.toList_inj.mp
  rw [Array.toList_map, stockR_toList, stockR_toList]
  exact h

/-- **The row condition of every pass-`0` face**, from the generator (`rowShiftG_census`): the
launch tile's `zm` face is the designed exception; the head's last `zp` face keeps its receivers
before the last pass. -/
theorem rowShift_censusG (j r : ℕ) (hr : r < 876) (hj : j ≤ 7 ∨ (j ≤ 8 ∧ r ≠ 432 ∧ r ≠ 875))
    (d : Direction 3) : launchZmB r d = true ∨ RowShiftDir (876 * j) r d := by
  rcases rowShiftG_census j r hr hj (idx d) with ⟨h4, hr0⟩ | h
  · left
    have hd := idx_four d h4
    subst hd
    rcases hr0 with rfl | rfl <;> rfl
  · exact Or.inr (rowShiftDir_of_G _ _ _ h)

end Tile.Construction.Passes.Fup.StockG



end

-- source: Tile.Construction.Passes.Fup.RouteShift
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.TypedTables (stationT)

open Tile.Construction.Passes.Fup.TypedRows (headT_row_lt stationT_lu_cell segT_row_ne_lu firstT_row_ne_lu headT_row_ne_lu)

theorem shiftOK_of_rowShift {n : ℕ} {occupied : List Cell} {e : Entry}
    (hr : ∀ d, launchZmB e.row d = true ∨ RowShiftDir n e.row d)
    (hc : excCoveredB occupied e = true) : ShiftOK n occupied e := by
  intro d
  rcases hr d with hz | h
  · simp only [launchZmB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hz
    obtain ⟨rfl, hl⟩ := hz
    left
    simp only [excCoveredB, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hc
    rcases hc with ⟨h0, h1⟩ | hc
    · rcases hl with hl | hl
      · exact absurd hl h0
      · exact absurd hl h1
    · exact hc
  · exact Or.inr h

theorem shiftOK_body (j : Fin 9) {occupied : List Cell} {e : Entry} (he : e ∈ bodyEntries)
    (hc : excCoveredB occupied e = true) : ShiftOK (876 * j.val) occupied e := by
  have hr : e.row < 876 := bodyEntries_row_lt e he
  have hne := bodyEntries_row_ne e he
  exact shiftOK_of_rowShift
    (Tile.Construction.Passes.Fup.StockG.rowShift_censusG j.val e.row hr
        (Or.inr ⟨by omega, hne.1, hne.2⟩)) hc

/-- Off the LU rows `0`, `433` an entry is covered. -/
theorem excCovered_of_row (occupied : List Cell) {e : Entry} (h0 : e.row ≠ 0) (h433 : e.row ≠ 433) :
    excCoveredB occupied e = true := by
  have a : (e.row != 0) = true := bne_iff_ne.mpr h0
  have b : (e.row != 433) = true := bne_iff_ne.mpr h433
  show ((e.row != 0 && e.row != 433) || decide (cellNbr e.cell zm ∈ occupied)) = true
  rw [a, b]
  rfl

/-- An entry whose `zm` neighbour is a blocker is covered. -/
theorem excCovered_of_nbr {occupied : List Cell} {e : Entry} (h : cellNbr e.cell zm ∈ occupied) :
    excCoveredB occupied e = true := by
  unfold excCoveredB
  rw [decide_eq_true h, Bool.or_true]

/-- A route entry (no LU row) is covered by any blockers. -/
theorem excCovered_route (occupied : List Cell) {l : List Entry}
    (h : ∀ e ∈ l, e.row ≠ 0 ∧ e.row ≠ 433) : l.all (excCoveredB occupied) = true :=
  List.all_eq_true.mpr fun e he => excCovered_of_row occupied (h e he).1 (h e he).2

/-- A station entry at an LU row is the launch `(-1,1,1)`, whose `zm` neighbour `(-1,1,0)` is a
station blocker. -/
theorem excCovered_station (q : Tile.Construction.Passes.Lift.Lift1J.Parity) (b final : Bool) :
    (stationT q b).all
      (excCoveredB [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]) =
          true := by
  refine List.all_eq_true.mpr fun (e : Entry) he => ?_
  by_cases hr : e.row = 0 ∨ e.row = 433
  · obtain ⟨h1, h2, h3⟩ := stationT_lu_cell q b e he hr
    apply excCovered_of_nbr
    have hc : e.cell = ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
      show (e.1, e.2.1, e.2.2.1) = _
      rw [h1, h2, h3]
    have hz : cellNbr ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) zm = ((-1 : ℤ), (1 : ℤ), (0 : ℤ)) := by
      first | rfl | decide
    rw [hc, hz]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))
  · exact excCovered_of_row _ (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h))

theorem covered_fast :
    (∀ p b final : Bool, (stationTable 0 p b).all
      (excCoveredB [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]) =
        true) ∧
    (∀ p east final : Bool, (segTable 0 p east).all
      (excCoveredB [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]) =
        true) ∧
    (∀ p : Bool, (prefixTable 0 p).all
      (excCoveredB [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]) =
        true) ∧
    (∀ p : Bool, (headTable 0 p).all (excCoveredB [((-1 : ℤ), (8 : ℤ), (5 : ℤ))]) =
      true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p b final
    cases p <;> cases b
    · exact excCovered_station .even false final
    · exact excCovered_station .even true final
    · exact excCovered_station .odd false final
    · exact excCovered_station .odd true final
  · intro p east final
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_ne_lu .even false e' he'
    · exact segT_row_ne_lu .even true e' he'
    · exact segT_row_ne_lu .odd false e' he'
    · exact segT_row_ne_lu .odd true e' he'
  · intro p
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_ne_lu .even e' he'
    · exact firstT_row_ne_lu .odd e' he'
  · intro p
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact headT_row_ne_lu .even e' he'
    · exact headT_row_ne_lu .odd e' he'

theorem shiftOK_seg (j : Fin 9) (p east final : Bool) :
    ∀ e ∈ segTable 0 p east, ShiftOK (876 * j.val)
      [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      e := by
  intro e he
  apply shiftOK_body j _ (List.all_eq_true.mp (covered_fast.2.1 p east final) e he)
  cases p <;> cases east <;> simp only [bodyEntries, List.mem_append, he, true_or, or_true]

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.TemplateTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TemplateTables

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TypedTables (rowOf rowOf_link entOf stationT_mem)

open Tile.Construction.Passes.Fup.TypedRows (launchIdx allT_launch row_lt_of_get route_mem_TR route_mem_seg route_mem_HR)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_base codeG_shift codeG_decomp codeG_fan bucketG mem_bucketG bucketG_sorted tlab_occ enc0_lu_lt)

open Tile.Construction.Passes.Fup.G4Faces (allT allT_length tlab_eq recvG launch_face)

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Fup.StockG (stockR_toList)

theorem segP_ent (p east : Bool) : (segP (par p) east).map ent = segTable 0 p east := by
  have h : (if east then segEastRaw 0 p else segWestRaw 0 p) =
      (LoR east ++ WR).map (entOf (-31) (rtL (par p))) := by
    cases p <;> cases east <;> rfl
  rw [segTable, h, segP]
  simp only [List.map_map]
  rfl

theorem route_tmpl {p : Parity} {l : List MoveR} (dx sx : ℤ)
    (hl : ∀ m ∈ l, faces (relabel (rtL p) m.2) ∈ templates0) :
    Tmpl ((l.map (pl dx (rtL p))).map (shP sx)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
  exact hl m hm

theorem segP_tmpl (p : Parity) (east : Bool) : Tmpl (segP p east) :=
  route_tmpl _ _ fun _ hm => route_mem_seg p east hm

theorem rowOf_lt {t : FTile} (h : faces t ∈ templates0) : rowOf t < 876 :=
  row_lt_of_get (rowOf_link t h)

end Tile.Construction.Passes.Fup.TemplateTables



end

-- source: Tile.Construction.Passes.Fup.IdentityWalk
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityWalk

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (directions)

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Lift.Lift1J (Parity dirF searchDir stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (dirR TR LoR WR HR)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.TemplateTables (FLab Pl pl shP par stationP prefixP segP headP exitOf stepT walkT stationRt segRt prefixRt stationWalkB segWalkB prefixWalkB headWalkB dirFL idS)

open Tile.Construction.Passes.Fup.IdentityTiles (stationLab routeLab stL_eq rtL_eq IdState routeLab_state written_idS)

theorem dirFL_eq (γ : FLab) (h : IdState γ) : dirFL γ = idDir γ := by
  cases γ with
  | inl g =>
    cases g with
    | rdr _ _ l => exact Eq.refl (dirF l)
    | prv p s b l =>
      have hs : s = idS := h
      subst hs
      change searchDir p b (Tile.Construction.Passes.Lift.Lft1Control.written idS b) l =
        searchDir p b b l
      rw [written_idS]
  | inr r => exact Eq.refl (dirR r)

theorem stepT_eq (a b : Pl) (d : Direction 3) (ha : IdTile a) : stepT a b d = idStep a b d := by
  unfold stepT idStep
  cases h : a.2 d with
  | none => exact Eq.refl false
  | some γ => simp only [dirFL_eq γ (ha d γ h)]

theorem walkT_eq : ∀ (occupied : List Cell) (L : List Pl), (∀ x ∈ L, IdTile x) →
    walkT occupied L = idWalk occupied L
  | _, [], _ => by simp only [walkT, idWalk]
  | _, [_], _ => by simp only [walkT, idWalk]
  | occupied, a :: b :: rest, h => by
      have ih := walkT_eq (a.1 :: occupied) (b :: rest)
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hs := stepT_eq a b (cellDir a.1 b.1) (h a (List.mem_cons_self ..))
      simp only [walkT, idWalk, ih, hs]

theorem segP_eq (p : Parity) (east : Bool) : segP p east = idSegP p east := by
  unfold segP idSegP
  rw [rtL_eq]

theorem headP_eq (p : Parity) : headP p = idHeadP p := by
  unfold headP idHeadP
  rw [rtL_eq]

theorem allId_pl {α : Type} (dx : ℤ) (g : α → FLab) (hg : ∀ l, IdState (g l))
    (l : List (Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 α)) :
    AllId (l.map (pl dx g)) := by
  intro x hx d γ h
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
  change (m.2 d).map g = some γ at h
  cases hm : m.2 d with
  | none =>
    rw [hm] at h
    cases h
  | some l' =>
    have h' : some (g l') = some γ := by
      rw [hm] at h
      exact h
    cases h'
    exact hg l'

theorem allId_shP (sx : ℤ) {L : List Pl} (h : AllId L) : AllId (L.map (shP sx)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy

theorem allId_append {L L' : List Pl} (h : AllId L) (h' : AllId L') : AllId (L ++ L') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem allId_exitOf {L : List Pl} (h : AllId L) (c : Cell) : AllId (exitOf L c) := by
  intro y hy
  cases L with
  | nil => cases hy
  | cons x L =>
    have hy' : y = (c, x.2) := List.mem_singleton.mp hy
    subst hy'
    exact h x (List.mem_cons_self ..)

theorem allId_segP (p : Parity) (east : Bool) : AllId (idSegP p east) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

theorem allId_headP (p : Parity) : AllId (idHeadP p) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

theorem segRt_eq (p east final : Bool) : segRt p east final = idSegRt p east final := by
  unfold segRt idSegRt
  simp only [segP_eq, headP_eq]

theorem allId_segRt (p east final : Bool) : AllId (idSegRt p east final) := by
  unfold idSegRt
  cases final
  · exact allId_append (allId_segP _ _) (allId_exitOf (allId_segP _ _) _)
  · exact allId_append (allId_segP _ _) (allId_exitOf (allId_headP _) _)

/-- **The segment walk is the walk at the identity transition.** -/
theorem segWalkB_eq (p east final : Bool) : segWalkB p east final = idSegWalk p east final := by
  unfold segWalkB idSegWalk
  rw [segRt_eq]
  exact walkT_eq _ _ (allId_segRt p east final)

end Tile.Construction.Passes.Fup.IdentityWalk



end

-- source: Tile.Construction.Passes.Fup.ReturnCheckO
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ReturnCheckO

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

theorem idSegWalk_o_ff : Tile.Construction.Passes.Fup.IdentityWalk.idSegWalk true false
    false = true := by
  decide +kernel

theorem segWalk_o_ff : Tile.Construction.Passes.Fup.TemplateTables.segWalkB true false
    false = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.segWalkB_eq]
  exact idSegWalk_o_ff

theorem idSegWalk_o_ft : Tile.Construction.Passes.Fup.IdentityWalk.idSegWalk true false
    true = true := by
  decide +kernel

theorem segWalk_o_ft : Tile.Construction.Passes.Fup.TemplateTables.segWalkB true false
    true = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.segWalkB_eq]
  exact idSegWalk_o_ft

theorem idSegWalk_o_tf : Tile.Construction.Passes.Fup.IdentityWalk.idSegWalk true true
    false = true := by
  decide +kernel

theorem segWalk_o_tf : Tile.Construction.Passes.Fup.TemplateTables.segWalkB true true
    false = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.segWalkB_eq]
  exact idSegWalk_o_tf

theorem idSegWalk_o_tt : Tile.Construction.Passes.Fup.IdentityWalk.idSegWalk true true
    true = true := by
  decide +kernel

theorem segWalk_o_tt : Tile.Construction.Passes.Fup.TemplateTables.segWalkB true true true =
    true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.segWalkB_eq]
  exact idSegWalk_o_tt

theorem segWalk_o (east final : Bool) : Tile.Construction.Passes.Fup.TemplateTables.segWalkB
    true east final = true := by
  cases east <;> cases final
  exacts [segWalk_o_ff, segWalk_o_ft, segWalk_o_tf, segWalk_o_tt]

theorem seg_o (j : Fin 9) (east final : Bool) :
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable j true east ++ [segExit j true final]) = true := by
  rw [segTable_shift, segExit_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_seg j true east final)
    (Tile.Construction.Passes.Fup.TemplateTables.seg_route0 true east final (segWalk_o east final))

end Tile.Construction.Passes.Fup.ReturnCheckO



end

-- source: Tile.Construction.Passes.Fup.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Route

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

theorem seg_check (j : Fin 9) (p east final : Bool) :
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable j p east ++ [segExit j p final]) = true := by
  cases p
  · exact Tile.Construction.Passes.Fup.ReturnCheckE.seg_e j east final
  · exact Tile.Construction.Passes.Fup.ReturnCheckO.seg_o j east final

end Tile.Construction.Passes.Fup.Route



end

-- source: Tile.Construction.Passes.Fup.FanTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.TemplateTables (Pl ent par headP rowOf_lt lastStepT stepPart handoffB)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases c0_le codeG codeG_shift codeG_decomp labG_pass nextLab_last stockRowsT_fan bucketG mem_bucketG bucketG_sorted)

open Tile.Construction.Passes.Fup.G4Faces (recvG launch_face)

open Tile.Construction.Passes.Fup.G4Rows (luLab codeG_base tlab_occ enc0_lu_lt codeG_fan)

open Tile.Construction.Passes.Fup.G4Codec (enc0 enc0_spec)

open Tile.Construction.Passes.Fup.TypedRows (launchIdx)

open Tile.Construction.Passes.Fup.StockG (fcode_eq_codeG)

open Tile.Construction.Passes.Fup.TypedTables (rowOf)

open Tile.Construction.Passes.Fup.G4Codec (parityBit)

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Checker.FiniteSingletonTrace (directions mem_directions indexBucket)

/-- FAN's launch rows have a blank `xm` face. -/
theorem codeG_fanRow_xm (k : ℕ) (hk : k < 2) : codeG (7884 + k) 0 = 0 := by
  unfold codeG Tile.Construction.Passes.Fup.G4Rows.labG Tile.Construction.Passes.Fup.G4Rows.faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide

/-- Off the `zp` face a FUP row carries codes up to `7884` (a launch label sits on `zp` only). -/
theorem codeG_le_of_ne5 (s i : ℕ) (hs : s < 7884) (hi : i ≠ 5) : codeG s i ≤ 7884 := by
  have hm : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hle := c0_le (s % 876) i hm
  rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc', h⟩ | ⟨-, hl, -, -⟩
  · omega
  · rcases hc' with h8 | h8 <;> omega
  · exfalso
    rcases c0_cases (s % 876) i hm with ⟨-, h'⟩ | ⟨x, -, -, h', hxlt⟩ | ⟨p', k', hx, -⟩
    · omega
    · omega
    · exact hi (launch_face _ i hm _ hx rfl).1

/-- The computed receiver bucket of a direction is the generator's (`stockR_toList`'s argument). -/
theorem bucket_toList (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList = bucketG (idx e) u := by
  apply Tile.Construction.Passes.Fup.G4Rows.eq_of_mem_iff (bucket_inc _ _) (bucketG_sorted _ _)
  intro x
  rw [mem_bucket, mem_bucketG, fcode_eq_codeG]

/-- No `xm` face carries FAN's `ln 0` codes `7887`, `7888` (they sit on FAN's launch rows' `xp`). -/
theorem xm_bucket_fanLn (b : ℕ) (hb : b < 2) :
    indexBucket (directionRows xm) (7887 + b) = #[] := by
  apply Array.toList_inj.mp
  rw [bucket_toList]
  show bucketG 0 (7887 + b) = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s hs
  rw [mem_bucketG] at hs
  obtain ⟨hs, hc⟩ := hs
  by_cases hfan : 7884 ≤ s
  · have h := codeG_fanRow_xm (s - 7884) (by omega)
    rw [show 7884 + (s - 7884) = s by omega] at h
    omega
  · have := codeG_le_of_ne5 s 0 (by omega) (by decide)
    omega

end Tile.Construction.Passes.Fup.FanTables



end

-- source: Tile.Construction.Passes.Fup.FanJForm
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanJForm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver

open Tile.Construction.Travel.TdnJ (oneTileSystem)

section FUP

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.All (fupDriver)

theorem refFup_tileSet : refFup.tileSet = tileSet := by
  simp only [refFup, oneTileSystem]

theorem refFup_glue : refFup.glue = physics := rfl

theorem fupIndex_checkRef : portIndex.checkB refFup.tileSet = true := by
  rw [refFup_tileSet]; exact portIndex_check

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

end FUP

end Tile.Construction.Passes.Fup.FanJForm



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem check_tail {occ : List Cell} {a b : Entry} {rest : List Entry}
    (h : rawRouteCheck occ (a :: b :: rest) = true) :
    rawRouteCheck (a.cell :: occ) (b :: rest) = true := by
  simp only [rawRouteCheck, Bool.and_eq_true] at h
  exact h.2

section Root

variable (root : Root)

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem mode_ne_side (stem : String) (μ : Mode) (s : String) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side s side)
          k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s false j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s true j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

theorem rlab_closed (name : String) (args : List String) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Labels.SourceSpell.rlab name args) := by
  unfold Tile.Construction.Labels.SourceSpell.rlab Tile.Construction.Labels.SourceSpell.lab
  exact append_closed _

theorem guide_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem launch_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem query_ne_oldFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e ≠
        some (framedQuery q j) := by
  intro h
  obtain ⟨stem,μ,hm⟩ := query_mode q
  rcases oldFork_faces k p e _ h with hg | hr | hn
  · exact mode_ne_closed stem μ _ (guide_closed p) j k
      (by simpa only [framedQuery,hm] using hg)
  · exact mode_ne_side stem μ _ j k 0 (by simpa only [framedQuery,hm] using hr)
  · exact mode_ne_closed stem μ _ (launch_closed p) j k
      (by simpa only [framedQuery,hm] using hn)

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

theorem query_ne_seamFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork k p e ≠ some (framedQuery q j) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
  split_ifs with he
  · intro h
    obtain ⟨stem,μ,hm⟩ := query_mode q
    exact mode_ne_side stem μ _ j 2 (k+2)
      (by simpa only [framedQuery,hm,seamLabel_eq] using (Option.some.inj h).symm)
  · exact query_ne_oldFork q j k p e

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Seed.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Whole physical deletion is impossible for any family whose actual
face classifier excludes every framed excursion signature. -/
theorem foreign_not_E (F : Tile.Construction.Family.Family String) (hF : Foreign F)
    (t : PhysicalTile 3 String) (ht : t ∈ F.stock) : t ∉ E := by
  intro hE
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      hE
  have hm : t ∈ F.fibre e (some (framedQuery (.excursion μ p ph b f z n) j)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hF.1 (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

end Tile.Construction.Seed.Seed



end

-- source: Tile.Construction.Native.DispDataPB
section

open Tile.Construction.Native.DispData (FTile CodeData)

set_option autoImplicit false

set_option quotPrecheck false

noncomputable section

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.DispDataPB

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Passes.Fup.FanJForm (refFup)

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced seedClosure)

open Tile.Construction.Native.RotatedRef (FaceRel SpellFaithful faceMap)

open Tile.Construction.Passes.Fan.Core (Parity Bay)

open Tile.Construction.Passes.Fan.Driver (fanDriver)

open Tile.Construction.Passes.Fan.Station (stationFamily)

open Tile.Construction.Passes.Fan.Route (headPoints segmentPiece)

open Tile.Construction.Passes.Fan.StructuralRouteRoles (routeRoleFamily)

open Tile.Construction.Passes.Fan.HeadSegments (headPositionNat)

open Tile.Construction.Passes.Fan.HeadRanges (headMoveNat)

open Tile.Construction.Passes.Fan.HeadForkSteps (gatePosition)

open Tile.Construction.Passes.Fan.LowerWestRoute (lowerWestRoute westMoveNat)

open Tile.Construction.Passes.Fan.LowerSteps (lowerMoveNat)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

variable {D : CodeData (code := code) (hcode := hcode)}

/-- The FUP schedule still needs source membership and shared-tile exclusion. -/
theorem fup_owned_of_ref {t : FTile} (ht : t ∈ refFup.tileSet)
    (hn : t ∉ Tile.Construction.Passes.Fup.Restrict.excludedTiles) : t ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
      Tile.Construction.Family.Family.stock_ofFinset]
  exact Finset.mem_sdiff.mpr ⟨ht, hn⟩

end Tile.Construction.Native.DispDataPB

end



end

-- source: Tile.Construction.Intake.MigratedCore
section

set_option autoImplicit false

namespace Tile.Construction.Intake.MigratedCore

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Family)

open Tile.Construction.Passes.Fup.FanJForm (refFup)

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced seedClosure)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Platform.TileNumbering.platform Tile.Construction.Passes.Fup.FanJForm.refFup
      Tile.Construction.Passes.Fup.PieceGenerated.tileSet

theorem inventoryTileAt_of_lookup (i : Nat)
    (r : Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
    (h : Tile.Construction.Passes.Fup.PieceGenerated.tileRows[i]? = some r) :
    Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt i = r.toPhysical := by
  unfold Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
      Tile.Construction.Passes.Fup.PieceGenerated.tileRowArray
  rw [List.getElem?_toArray, h]
  rfl

/-- FAN's two launch rows `7884 + k` of the encoded stock (no other row is read). -/
theorem tileRows_fan (k : Nat) (hk : k < 2) :
    Tile.Construction.Passes.Fup.PieceGenerated.tileRows[7884 + k]? =
      some (Tile.Construction.Passes.Fup.G4Rows.encodeRow
        ([Tile.Construction.Passes.Fup.TypedFamily.fanRowT .even,
            Tile.Construction.Passes.Fup.TypedFamily.fanRowT .odd].getD k [])) := by
  have hlt : 7884 + k < Tile.Construction.Passes.Fup.G4Rows.stockRowsT.length := by
    rw [Tile.Construction.Passes.Fup.G4Rows.stockRowsT_length]
    omega
  change Tile.Construction.Passes.Fup.G4Rows.tileRowsG[7884 + k]? = _
  unfold Tile.Construction.Passes.Fup.G4Rows.tileRowsG
  rw [List.getElem?_map,
      List.getElem?_eq_getElem hlt, ← Tile.Construction.Passes.Fup.G4Rows.getD_of_lt _ [] _ hlt,
    Tile.Construction.Passes.Fup.G4Rows.stockRowsT_fan k] <;> rfl

/-- Only the two boundary rows are read, through FAN's typed launch rows. -/
theorem fupLaunchTile_row (p : Bool) :
    fupLaunchTile p =
      (if p then (⟨0, 7887, 0, 0, 7885, 0⟩ : Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
        else ⟨0, 7888, 0, 0, 7886, 0⟩).toPhysical := by
  cases p
  · change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7885 = _
    apply inventoryTileAt_of_lookup
    exact (tileRows_fan 1 (by decide)).trans (by decide)
  · change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7884 = _
    apply inventoryTileAt_of_lookup
    exact (tileRows_fan 0 (by decide)).trans (by decide)

/-- Both boundary placeholders are exactly the removed reference rows. -/
theorem fupLaunchTile_excluded (p : Bool) :
    fupLaunchTile p ∈ Tile.Construction.Passes.Fup.Restrict.excludedTiles := by
  unfold Tile.Construction.Passes.Fup.Restrict.excludedTiles
  rw [Tile.Construction.Passes.Fup.Restrict.excludedRows_eq, List.mem_toFinset]
  cases p
  · have h : fupLaunchTile false =
        (Tile.Construction.Passes.Fup.G4Rows.encodeRow
            (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .odd)).toPhysical := by
      change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7885 = _
      exact inventoryTileAt_of_lookup _ _ (tileRows_fan 1 (by omega))
    rw [h]
    exact List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  · have h : fupLaunchTile true =
        (Tile.Construction.Passes.Fup.G4Rows.encodeRow
            (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .even)).toPhysical := by
      change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7884 = _
      exact inventoryTileAt_of_lookup _ _ (tileRows_fan 0 (by omega))
    rw [h]
    exact List.mem_map_of_mem List.mem_cons_self

theorem fupLaunchTile_ne : fupLaunchTile false ≠ fupLaunchTile true := by
  rw [fupLaunchTile_row, fupLaunchTile_row]
  intro h
  have hx := congrFun h Tile.Checker.TreeStock.xp
  revert hx
  decide +kernel

/-- The existing cardinality theorem and the two literal memberships identify
all excluded receivers without scanning the inventory. -/
theorem excludedTiles_eq_launch : Tile.Construction.Passes.Fup.Restrict.excludedTiles =
    {fupLaunchTile false, fupLaunchTile true} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact fupLaunchTile_excluded false
    · have he := Finset.mem_singleton.mp ht
      subst t
      exact fupLaunchTile_excluded true
  · rw [Tile.Construction.Passes.Fup.Restrict.excludedTiles_card, Finset.card_pair fupLaunchTile_ne]

theorem take_not_mem_drop {α : Type} {x : α}
    (xs : List α) (k : Nat) (hn : xs.Nodup) (hx : x ∈ xs.take k) :
    x ∉ xs.drop k := by
  induction k generalizing xs with
  | zero => simp at hx
  | succ k ih =>
      cases xs with
      | nil => simp at hx
      | cons y ys =>
          have hnd := List.nodup_cons.mp hn
          simp only [List.take_succ_cons, List.mem_cons] at hx
          simp only [List.drop_succ_cons]
          rcases hx with rfl | hx
          · intro hd
            exact hnd.1 (List.Sublist.mem hd (List.drop_sublist k ys))
          · exact ih ys hnd.2 hx

/-- A numeric row in the genuine source prefix is owned. The proof uses the
already checked physical-row nodup theorem, not a new stock comparison. -/
theorem inventoryTileAt_owned (i : Nat) (hi : i < 7884) :
    Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt i ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  have hil : i < Tile.Construction.Passes.Fup.PieceGenerated.tileRows.length := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length]
    change i < 7886
    omega
  have htake : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt i ∈
      (Tile.Construction.Passes.Fup.PieceGenerated.tileRows.take 7884).map
        Tile.Construction.Passes.Fup.PieceGenerated.TileRow.toPhysical := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_eq_get i hil]
    apply List.mem_map.mpr
    refine ⟨Tile.Construction.Passes.Fup.PieceGenerated.tileRows[i], ?_, rfl⟩
    have hk : i < (Tile.Construction.Passes.Fup.PieceGenerated.tileRows.take 7884).length := by
      simp only [List.length_take]
      omega
    have hm := List.getElem_mem hk
    simpa only [List.getElem_take] using hm
  rw [List.map_take] at htake
  have hn := Tile.Construction.Passes.Fup.RestrictPhysicalCore.physicalRows_nodup
    Tile.Construction.Passes.Fup.RestrictAnchorCert.generated_anchor_nodup
  rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
      Tile.Construction.Family.Family.stock_ofFinset]
  apply Finset.mem_sdiff.mpr
  constructor
  · exact Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_mem i (by
      change i < 7886
      omega)
  · intro he
    change _ ∈ ((Tile.Construction.Passes.Fup.PieceGenerated.tileRows.drop 7884).map
      Tile.Construction.Passes.Fup.PieceGenerated.TileRow.toPhysical).toFinset at he
    have hd := List.mem_toFinset.mp he
    rw [List.map_drop] at hd
    exact take_not_mem_drop _ 7884 hn htake hd

/-- An internal tile of a checked route has two distinct receiver directions.
The backward receiver is the already placed predecessor, so the forward
singleton cannot point back into that occupied cell. -/
theorem route_middle_two_receiver_directions
    {L : Type} [DecidableEq L] (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position 3))
    (first middle last : Position 3 × PhysicalTile 3 L)
    (d e : Direction 3) (hfirst : first.2 ∈ S.tileSet)
    (hleft : LocalStepOK S index occupied ⟨first, d, middle⟩)
    (hright : LocalStepOK S index (insert first.1 occupied) ⟨middle, e, last⟩) :
    ∃ d' e', d' ≠ e' ∧ (incomingTiles S middle.2 d').Nonempty ∧
      (incomingTiles S middle.2 e').Nonempty := by
  have hmiddle : middle.2 ∈ incomingTiles S first.2 d := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex, hleft.2.2.1]
    exact Finset.mem_singleton_self _
  have hback : first.2 ∈ incomingTiles S middle.2 d.opposite := by
    apply mem_incomingTiles.mpr
    refine ⟨hfirst, ?_⟩
    rw [Direction.opposite_opposite, S.glue.interactionLaw.symmetric]
    exact (mem_incomingTiles.mp hmiddle).2
  have hforward : last.2 ∈ incomingTiles S middle.2 e := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex, hright.2.2.1]
    exact Finset.mem_singleton_self _
  refine ⟨d.opposite, e, ?_, ⟨first.2, hback⟩, ⟨last.2, hforward⟩⟩
  intro he
  have hpos : last.1 = first.1 := by
    rw [← hright.1, ← he, ← hleft.1, nbr_nbr_opposite]
  apply hright.2.1
  rw [hpos]
  exact Finset.mem_insert_self first.1 occupied

end

end Tile.Construction.Intake.MigratedCore



end

-- source: Tile.Construction.Passes.Fup.PieceOwned
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceOwned

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Intake.MigratedCore

open Tile.Construction.Passes.Fup.FanJForm (refFup refFup_glue fupIndex_checkRef)

noncomputable section

theorem bonus_xm_4537 : (portXmRows[7887]?).getD #[] = #[] :=
  Tile.Construction.Passes.Fup.FanTables.xm_bucket_fanLn 0 (by decide)

theorem bonus_xm_4556 : (portXmRows[7888]?).getD #[] = #[] :=
  Tile.Construction.Passes.Fup.FanTables.xm_bucket_fanLn 1 (by decide)

theorem launch_indices_empty (p : Bool) (d : Direction 3) (hd : d ≠ zm) :
    receiverIndices (fupLaunchTile p) d = #[] := by
  rcases d with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;> cases p <;>
    simp [receiverIndices, fupLaunchTile_row, TileRow.toPhysical,
      Tile.Construction.Passes.Fup.PieceGenerated.mk, decodePort, faceCode, directionRows,
      indexBucket, xm, xp, ym, yp, zm, zp, Direction.opposite, AxisSign.opposite,
      bonus_xm_4537, bonus_xm_4556] at hd ⊢

theorem launch_incoming_only_zm (p : Bool) (d : Direction 3)
    (h : (incomingTiles refFup (fupLaunchTile p) d).Nonempty) : d = zm := by
  by_contra hd
  rw [← indexedIncoming_eq_incomingTiles refFup portIndex fupIndex_checkRef,
    ← receivers_eq refFup refFup_glue, receivers_indices,
    launch_indices_empty p d hd] at h
  simpa using h

theorem checked_middle_owned (occ : List Cell) (a b c : Entry)
    (rest : List Entry)
        (ha : inventoryTileAt a.row ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock)
    (hc : rawRouteCheck occ (a :: b :: c :: rest) = true) :
    inventoryTileAt b.row ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  have hr := rawRouteCheck_sound refFup refFup_glue _ _ hc
  change (∃ d, LocalStepOK refFup portIndex (occ.map cellPos).toFinset
      ⟨decodeEntry a,d,decodeEntry b⟩) ∧ _ at hr
  obtain ⟨⟨d,hd⟩,hr⟩ := hr
  obtain ⟨⟨e,he⟩,hr⟩ := hr
  have haRef : inventoryTileAt a.row ∈ refFup.tileSet := by
    rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
        Tile.Construction.Family.Family.stock_ofFinset] at ha
    exact (Finset.mem_sdiff.mp ha).1
  have htwo := route_middle_two_receiver_directions refFup portIndex fupIndex_checkRef
    (occ.map cellPos).toFinset (decodeEntry a) (decodeEntry b) (decodeEntry c)
    d e haRef hd he
  have hbRef : inventoryTileAt b.row ∈ refFup.tileSet := by
    have hm : (decodeEntry b).2 ∈ incomingTiles refFup (decodeEntry a).2 d := by
      rw [← indexedIncoming_eq_incomingTiles refFup portIndex fupIndex_checkRef,hd.2.2.1]
      exact Finset.mem_singleton_self _
    exact (mem_incomingTiles.mp hm).1
  apply Tile.Construction.Native.DispDataPB.fup_owned_of_ref hbRef
  rw [excludedTiles_eq_launch]
  intro hb
  have hbonus : ∃ p, inventoryTileAt b.row = fupLaunchTile p := by
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact ⟨false,hb⟩
    · exact ⟨true,Finset.mem_singleton.mp hb⟩
  obtain ⟨p,hp⟩ := hbonus
  obtain ⟨d',e',hne,hd',he'⟩ := htwo
  change (incomingTiles refFup (inventoryTileAt b.row) d').Nonempty at hd'
  change (incomingTiles refFup (inventoryTileAt b.row) e').Nonempty at he'
  rw [hp] at hd' he'
  exact hne ((launch_incoming_only_zm p d' hd').trans
    (launch_incoming_only_zm p e' he').symm)

/-- The appended successor supplies the final emitted entry's forward step;
it is not itself required to be owned or emitted. -/
theorem checked_table_owned (occ : List Cell) (tbl : List Entry) (ex : Entry)
    (hc : rawRouteCheck occ (tbl ++ [ex]) = true)
    (hf : ∀ a, tbl.head? = some a → inventoryTileAt a.row ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock) :
    ∀ a ∈ tbl, inventoryTileAt a.row ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  induction tbl generalizing occ with
  | nil => simp
  | cons a rest ih =>
      have ha := hf a rfl
      cases rest with
      | nil => simpa using ha
      | cons b rest =>
          have hb : inventoryTileAt b.row ∈
              Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
            cases rest with
            | nil => exact checked_middle_owned occ a b ex [] ha hc
            | cons c rest => exact checked_middle_owned occ a b c (rest ++ [ex]) ha hc
          have ht := Tile.Construction.Passes.Fup.Links.check_tail hc
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ha
          · exact ih (a.cell :: occ) ht (by intro v hv; cases hv; exact hb) m hm

/-- The first row of a generated table is a template row
(`Tile.Construction.Passes.Fup.TemplateTables.rowOf_lt`). -/
theorem headD_ent_row_lt {L : List Tile.Construction.Passes.Fup.TemplateTables.Pl}
    (hL : Tile.Construction.Passes.Fup.TemplateTables.Tmpl L) :
    ((L.map Tile.Construction.Passes.Fup.TemplateTables.ent).headD (0, 0, 0, 0)).row < 876 := by
  cases L with
  | nil => exact Nat.zero_lt_succ _
  | cons x L => exact Tile.Construction.Passes.Fup.TemplateTables.rowOf_lt
                  (hL x (List.mem_cons.mpr (Or.inl rfl)))

theorem segRow_lt (j : Fin 9) (p east : Bool) :
    Tile.Construction.Passes.Fup.RouteTables.segRow j p east < 7884 := by
  have h0 : Tile.Construction.Passes.Fup.RouteTables.segRow 0 p east < 876 := by
    unfold Tile.Construction.Passes.Fup.RouteTables.segRow
    rw [← Tile.Construction.Passes.Fup.TemplateTables.segP_ent]
    exact headD_ent_row_lt (Tile.Construction.Passes.Fup.TemplateTables.segP_tmpl _ _)
  have hj := j.isLt
  rw [Tile.Construction.Passes.Fup.RouteTables.segRow_shift]
  omega

theorem segment_owned (j : Fin 9) (p east : Bool) :
    ∀ a ∈ Tile.Construction.Passes.Fup.RouteTables.segTable j p east,
      inventoryTileAt a.row ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  apply checked_table_owned _ _ _ (Tile.Construction.Passes.Fup.Route.seg_check j p east false)
  intro a ha
  have he := Option.some.inj ((Tile.Construction.Passes.Fup.RouteTables.segTable_head j p
      east).symm.trans ha)
  cases he
  exact inventoryTileAt_owned _ (segRow_lt j p east)

end

end Tile.Construction.Passes.Fup.PieceOwned



end

-- source: Tile.Construction.Intake.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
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

theorem seam_eq : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam =
    Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        Tile.Construction.Labels.Inventory.r5Inventory := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The seam repair of a pre-repair tile lies in the seam inventory. -/
theorem seam_mem_U5 {f : Tile.Construction.Labels.Inventory.Fam} {T : PhysicalTile 3 String}
    (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  rw [seam_eq,Tile.Construction.FrameZero.ApexSeamRepair.stock_mapInventory]
  exact Finset.mem_image_of_mem _ (Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f,hT⟩)

/-- The seam repair of a tile of a non-F family is not a deleted DELAY tile. -/
theorem seam_not_E {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  by_cases h : ∃ (k : Fin 4) (p : Bool), T =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p
  · obtain ⟨k,p,rfl⟩ := h
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    intro hE
    obtain ⟨e,μ,q,ph,b,f',z,n,j,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _
        hE
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_ne_seamFork _ j k p e he
  · push Not at h
    rw [Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne T h]
    exact Tile.Construction.Seed.Seed.foreign_not_E _
        (Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign f hf) T hT

/-- **The seam step**: the seam repair of a tile of a non-F family is a U* tile. -/
theorem seam_mem_star {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (seam_mem_U5 hT)
      (seam_not_E hf hT)

end

end Tile.Construction.Intake.Stock



end

-- source: Tile.Construction.Intake.DeliveryPrefixStock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixStock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId)

open Tile.Construction.Intake.DeliveryLinks (Move)

open Tile.Construction.Intake.DeliveryMoves

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem placed_stock (f : NativeFrame)
    (ms : List Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (hs : ∀ m ∈ ms, m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) :
    ∀ m ∈ placed f ms, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact hs a ha

open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin)

theorem fupTile_mem_star (side : Fin 4)
    (t : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile)
        (ht : t ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfam : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.fup side)).stock := by
    change Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile side t ∈
        (Tile.Construction.Passes.Fup.String.family side).stock
    apply Tile.Construction.Frames.Frozen.mem_stock_image
    rw [Tile.Construction.Passes.Fup.String.sourceFamily,Tile.Construction.Family.Family.stock_map]
    exact Finset.mem_image_of_mem _ ht
  have hn : ∀ (j : Fin 4) (p : Bool), Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile
      side t ≠
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
    intro j p he
    have hf := congrFun he (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm)
    rw [Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide] at hf
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile,
        Tile.Construction.Frames.Frozen.tile_apply,
      GlueLift.liftTile_apply, Option.map_map] at hf
    obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨rest,hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side l
    have hg : Tile.Construction.Family.ApexSeamF0GuideFree.GStem
        (Tile.Construction.Passes.Fup.String.labelName side l) := by
      rw [hrest]
      exact (Tile.Construction.Family.ApexSeamF0GuideFree.GStem.litB (by decide)).append rest
    exact hg.guideFree _ _ p hlabel
  rw [← Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _ hn]
  exact Tile.Construction.Intake.Stock.seam_mem_star (f := .fup side) trivial hfam

theorem fupRaw_stock (side : Fin 4) (offset : Position 3)
    (tbl : List Tile.Construction.Passes.Fup.PieceGenerated.Entry)
    (hs : ∀ e ∈ tbl, Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt e.row ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock) :
    ∀ m ∈ Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves side offset tbl,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  exact fupTile_mem_star side _ (hs e he)

theorem fup_segment_stock_proof (root : Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) :
    ∀ m ∈ pieceMoves (.fupSegment root pass segment),
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply placed_stock
  exact fupRaw_stock root.side _ _ (Tile.Construction.Passes.Fup.PieceOwned.segment_owned pass
    (root.fupParity pass) (decide (segment.val = 0)))

end

end Tile.Construction.Intake.DeliveryPrefixStock



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.DeliveryPrefixStock in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId) in
open Tile.Construction.Intake.DeliveryLinks (Move) in
open Tile.Construction.Intake.DeliveryMoves in
open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf) in
open Tile.Construction.Passes.Delay.Core (Label) in
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin) in
theorem solution :
    ∀ (root : Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length),
    ∀ m ∈ pieceMoves (.fupSegment root pass segment),
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  @Tile.Construction.Intake.DeliveryPrefixStock.fup_segment_stock_proof
end
