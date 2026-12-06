-- Prove2me | solution 1 for Tile.Construction.Intake.PreEntryScript.preEntryScript
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:48:33.006806+00:00
-- url     : https://prove2.me/submissions/8685eb24-06e0-4aef-92d4-101a057822ca

import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows
import Theorems.hex_fe.hex_c2.Thm_Tile_Construction_Progress_CaseEntrySf_station_mem_stock
import Theorems.hex_26.hex_df.Thm_Tile_Construction_Intake_PreEntryScript_ret_moves_stock
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
import Theorems.hex_5f.hex_81.Thm_Tile_Construction_Intake_PreEntryScript_script_chain
import Theorems.hex_df.hex_86.Thm_Tile_Construction_Intake_PreEntryScript_claim_plan
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf
import Theorems.hex_b5.hex_bb.Thm_Tile_Construction_Native_CD_nativeCd_eq_repaired
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Gadgets.CertifiedRouteFromRouteOK
section

set_option autoImplicit false

namespace Tile.Gadgets.CertifiedRouteFromRouteOK

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Receiver membership supplies stock membership for every successor.  The
first tile is not a receiver in `RouteOK`, so its membership is the one
independent inventory premise. -/
theorem routeOK_tiles_mem (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position d))
    (first : PhysicalMove (d := d) (Label := Label))
    (rest : List (PhysicalMove (d := d) (Label := Label)))
    (hfirstMem : first.2 ∈ S.tileSet)
    (hroute : RouteOK S index occupied (first :: rest)) :
    ∀ move ∈ first :: rest, move.2 ∈ S.tileSet := by
  induction rest generalizing occupied first with
  | nil =>
      intro move hmove
      have heq : move = first := by simpa using hmove
      subst move
      exact hfirstMem
  | cons next tail ih =>
      obtain ⟨⟨out, hlocal⟩, htail⟩ := hroute
      have hfibre := hlocal.2.2.1
      have hnextMem : next.2 ∈ S.tileSet := by
        have hmem : next.2 ∈ indexedIncoming S index first.2 out := by
          rw [hfibre]
          simp
        rw [indexedIncoming_eq_incomingTiles S index hindex] at hmem
        exact (mem_incomingTiles.mp hmem).1
      intro move hmove
      rcases List.mem_cons.mp hmove with rfl | hrest
      · exact hfirstMem
      · exact ih (insert first.1 occupied) next hnextMem htail move hrest

end Tile.Gadgets.CertifiedRouteFromRouteOK



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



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

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Return.SourceDecomposition
section

set_option autoImplicit false

namespace Tile.Construction.Return.SourceDecomposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem walk_no_ain_mem_iff (t : PhysicalTile 3 String) :
    t ∈ walk11ContinuationNoAin0.stock ↔
      t ∈ walk11Continuation.stock ∧ some t ≠ retAin0? := by
  rw [walk11ContinuationNoAin0, Tile.Construction.Family.Family.mem_stock_restrict]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock _ i, hi⟩
  · rintro ⟨ht, hne⟩
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact ⟨i, hne, rfl⟩

theorem repair_stock :
    repair194.stock =
      (walk11ContinuationNoAin0.stock ∪ realC.stock) ∪ realD.stock := by
  simp only [repair194, Tile.Construction.Family.Family.stock_union]

theorem base_stock : base.stock = native255.stock ∪ repair194.stock := by
  exact Tile.Construction.Family.Family.stock_union native255 repair194

theorem repair_mem_iff (t : PhysicalTile 3 String) :
    t ∈ repair194.stock ↔
      (t ∈ walk11Continuation.stock ∧ some t ≠ retAin0?) ∨
      t ∈ realC.stock ∨ t ∈ realD.stock := by
  rw [repair_stock, Finset.mem_union, Finset.mem_union,
    walk_no_ain_mem_iff]
  simp only [or_assoc]

end Tile.Construction.Return.SourceDecomposition



end

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

/-- A serial cell always displays its incoming port. -/
theorem serial_in (a b : Direction 3 × Port) : serial a b a.1 = some a.2 := by
  simp [serial]

/-- Each C′ internal bond is present on the following cell's reverse face. -/
theorem c_edge_in (i : Fin 12) :
    sourceFaces (.c i.succ) (cStep i).opposite = some (.cEdge i) := by
  have h := serial_in (incoming cStep Port.cEdge (xp, .konn) i.succ)
    (outgoing cStep Port.cEdge (ym, .dEntry) i.succ)
  simpa [sourceFaces, incoming] using h

/-- Each continuation bond has its reverse occurrence. -/
theorem cont_edge_in (i : Fin 34) :
    sourceFaces (.cont i.succ) (contStep i).opposite = some (.contEdge i) := by
  have h := serial_in (incoming contStep Port.contEdge (zp, .dCont) i.succ)
    (outgoing contStep Port.contEdge (ym, .dEntry) i.succ)
  simpa [sourceFaces, incoming] using h

/-- The shared incoming KONN interface is present. -/
theorem c_first : sourceFaces (.c 0) xp = some .konn := rfl

/-- Continuation starts on the reverse face of the fork continuation output. -/
theorem cont_first : sourceFaces (.cont 0) zp = some .dCont := rfl

end Tile.Construction.Labels.CDprime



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

-- source: Tile.Construction.Return.Side
section

set_option autoImplicit false

namespace Tile.Construction.Return.Side

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem sideBase_stock (s : Fin 4) :
    (sideBase s).stock = Tile.Construction.Return.SourceDecomposition.repair194.stock.image
        (sideTile s) := by
  exact Tile.Construction.Family.Family.stock_map _ _

theorem retFamily_stock (j : Fin 4) :
    (retFamily j).stock = Tile.Construction.Return.SourceDecomposition.base.stock.image
        (Tile.Construction.Frames.Frozen.tile j) := by
  exact Tile.Construction.Frames.Frozen.stock_family j
      Tile.Construction.Return.SourceDecomposition.base

theorem sideFamily_stock (s j : Fin 4) :
    (sideFamily s j).stock =
      (Tile.Construction.Return.SourceDecomposition.repair194.stock.image (sideTile s)).image
        (Tile.Construction.Frames.Frozen.tile j) := by
  rw [sideFamily, Tile.Construction.Frames.Frozen.stock_family, sideBase_stock]

theorem sideFamily_mem_iff (s j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (sideFamily s j).stock ↔
      ∃ u ∈ Tile.Construction.Return.SourceDecomposition.repair194.stock,
        Tile.Construction.Frames.Frozen.tile j (sideTile s u) = t := by
  rw [sideFamily_stock]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨sideTile s u, ⟨u, hu, rfl⟩, rfl⟩

theorem frameStockCert : FrameStockCert :=
  ⟨sideBase_stock, retFamily_stock, sideFamily_stock⟩

end Tile.Construction.Return.Side



end

-- source: Tile.Construction.Frames.FrozenBgateSides
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenBgateSides

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp zp)

theorem stock_family (side outer : Fin 4) :
    (family side outer).stock = {key side outer} := by
  simp [family,Tile.Construction.Family.Family.stock_ofList]

end Tile.Construction.Frames.FrozenBgateSides



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

end Tile.Construction.Passes.Out.BtermLiftJ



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

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

/-- **A good route is a checked route**: with the predecessor and the blockers
occupied, the route cells distinct and vacant of the occupied set, a good
route satisfies `RouteOK` for the canonical index (every other face of a
placed tile looks at an occupied cell or admits nothing). -/
theorem routeOK_of_good {B : Finset (Position 3)} :
    ∀ (ms : List (PhysicalMove 3 L)) (pred : Position 3) (occ : Finset (Position 3)),
      GoodRoute S B pred ms → pred ∈ occ → B ⊆ occ → (ms.map Prod.fst).Nodup →
      (∀ m ∈ ms, m.1 ∉ occ) → RouteOK S (canonicalIndex S.tileSet) occ ms
  | [], _, _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _, _ => trivial
  | a :: b :: rest, pred, occ, ⟨⟨out, h1, h2, h3⟩, hr⟩, hpred, hB, hnd, hvac => by
    have hidx := indexedIncoming_eq_incomingTiles S (canonicalIndex S.tileSet)
      (canonicalIndex_checkB S.tileSet)
    refine ⟨⟨out, h1, hvac b (by simp), by rw [hidx]; exact h2, fun e he => ?_⟩, ?_⟩
    · rcases h3 e he with h | h | h
      · exact Or.inl (h ▸ hpred)
      · exact Or.inl (hB h)
      · exact Or.inr (by rw [hidx]; exact h)
    · have hnd' := List.nodup_cons.mp hnd
      refine routeOK_of_good (b :: rest) a.1 (insert a.1 occ) hr (Finset.mem_insert_self _ _)
        (hB.trans (Finset.subset_insert _ _)) hnd'.2 ?_
      intro m hm hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hnd'.1 (h ▸ List.mem_map_of_mem hm)
      · exact hvac m (List.mem_cons_of_mem _ hm) h

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem getLast_map_append {α β : Type} (f : α → β) (l : List α) (a : α) :
    ∀ A0 x, (l ++ [a]).map f = A0 ++ [x] → x = f a := by
  intro A0 x h
  rw [List.map_append, List.map_singleton] at h
  have := (List.append_inj' h rfl).2
  simp at this
  exact this.symm

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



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

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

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

-- source: Tile.Construction.Return.CdNativeJ
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P P_injective nbr_P GoodStep GoodRoute routeOK_of_good walk blk blk_sub mv_add getLast_map_append)

/-- The receiver of a port carries it on its receiving face. -/
theorem recv_face (p : Port) : tileOf (recvR p) (inDir p) = some p := by
  cases p with
  | konn => exact c_first
  | cEdge i => exact c_edge_in i
  | dEntry => rfl
  | dCont => exact cont_first
  | dStop => rfl
  | contEdge i => exact cont_edge_in i
  | dGate => rfl

/-- **Every face of the reference stock is the receiving face of its port, or points the
opposite way** (the source paths are serial; the fork's two outputs point opposite to their
receivers' faces). -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | konn =>
    simp only [tileOf, konnTile] at h
    split_ifs at h with he
    cases h
    right; rw [he]; rfl
  | gate =>
    simp only [tileOf, gateTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | role r =>
    cases r with
    | c i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | cont i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | fork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | stop =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · subst he hp; exact Or.inl ⟨rfl, rfl⟩
      · subst he hp; right; rfl

theorem refSys_tileSet : refSys.tileSet = refStock := rfl

theorem bond_pos_iff (a : GluePort Port) (p : Port) :
    0 < refSys.glue.interactionLaw.strength a (some p) ↔ a = some p := by
  cases a with
  | none => simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = p
    · subst h
      simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPh]
    · simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- **The receivers of a producing face are exactly the port's receiver** (no stock
enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (t : RT) (d : Direction 3) (p : Port) (ht : tileOf t d = some p)
    (hd : d = (inDir p).opposite) :
    incomingTiles refSys (tileOf t) d = {tileOf (recvR p)} := by
  ext u
  rw [mem_incomingTiles, Finset.mem_singleton, ht, bond_pos_iff, refSys_tileSet]
  constructor
  · rintro ⟨hu, hf⟩
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp hu
    rcases face_spec t' _ p hf with ⟨rfl, -⟩ | h
    · rfl
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨tileOf_mem _, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact recv_face p

/-- A blank face admits nothing. -/
theorem recv_blank (t : PhysicalTile 3 Port) (d : Direction 3) (ht : t d = none) :
    incomingTiles refSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < refSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

theorem stepB_sound (Bl : List Pt) (pred : Pt) (a b : Pt × RT) (s : Pt)
    (h : stepB Bl pred a b = true) :
    GoodStep refSys (blk s Bl) (P (pred + s)) (toMove s a) (toMove s b) := by
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h
  cases hp : tileOf a.2 d with
  | none => rw [hp] at hd; exact absurd hd (by simp)
  | some p =>
    rw [hp] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    obtain ⟨⟨⟨hdir, hrecv⟩, hcell⟩, hall⟩ := hd
    refine ⟨d, ?_, ?_, fun e he => ?_⟩
    · simp only [toMove]; rw [nbr_P, mv_add, hcell]
    · simp only [toMove]; rw [recv_out a.2 d p hp hdir, hrecv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      simp only [toMove]
      rcases this with ((h1 | h2) | h3) | h4
      · exact absurd h1 he
      · exact Or.inr (Or.inr (recv_blank _ _ h2))
      · left; rw [nbr_P, mv_add, h3]
      · right; left
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h4)

theorem routeB_sound (Bl : List Pt) (s : Pt) :
    ∀ (pred : Pt) (xs : List (Pt × RT)), routeB Bl pred xs = true →
      GoodRoute refSys (blk s Bl) (P (pred + s)) (xs.map (toMove s))
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
    simp only [routeB, Bool.and_eq_true] at h
    exact ⟨stepB_sound Bl pred a b s h.1, routeB_sound Bl s a.1 (b :: rest) h.2⟩

/-- C′ and the fork of `a_k`, `k ≥ 1`: the fork's stop face is blocked by `s`. -/
theorem head_checked_cont :
    routeB [sC] konnC (headPiece ++ [((-1, 3, -1), .role (.cont 0))]) = true := by
  decide

/-- C′ and the fork of `a_0`: the fork's cont face is blocked by `c`. -/
theorem head_checked_stop :
    routeB [cC] konnC (headPiece ++ [((-1, 2, 0), .role .stop)]) = true := by
  decide

/-- A period into a station `≥ 1`: its fork's stop face is blocked by that station's `s`. -/
theorem per_checked_cont :
    routeB [(-33, 2, 0)] forkC (perPiece ++ [((-33, 3, -1), .role (.cont 0))]) = true := by
  decide

/-- A period into `a_0`: its fork's cont face is blocked by `c`. -/
theorem per_checked_stop :
    routeB [(-33, 3, -1)] forkC (perPiece ++ [((-33, 2, 0), .role .stop)]) = true := by
  decide

/-- DSTOP and the gate. -/
theorem stop_checked : routeB [] forkC (stopPiece ++ [gateEntry]) = true := by
  decide

theorem perPiece_cons : perPiece = ((-1, 3, -1), .role (.cont 0)) :: perPiece.tail := rfl

theorem headPiece_cons : headPiece = ((-3, -4, -2), .role (.c 0)) :: headPiece.tail := rfl

theorem toMove_shift (y z : ℤ) (t : RT) (k : ℕ) :
    toMove (sh (k + 1)) ((-33, y, z), t) = toMove (sh k) ((-1, y, z), t) := by
  simp only [toMove, sh]
  congr 2
  ext <;> simp <;> ring

theorem persM_tailM_cons (k : ℕ) : ∃ C, persM k ++ tailM =
    (if k = 0 then toMove (sh 0) ((-1, 2, 0), .role .stop)
      else toMove (sh k) ((-1, 3, -1), .role (.cont 0))) :: C := by
  cases k with
  | zero => exact ⟨[toMove (sh 0) gateEntry], rfl⟩
  | succ k =>
    refine ⟨(perPiece.tail).map (toMove (sh (k + 1))) ++ persM k ++ tailM, ?_⟩
    rw [if_neg (Nat.succ_ne_zero k), persM]
    conv_lhs => rw [perPiece_cons]
    simp only [List.cons_append, List.map_cons, List.append_assoc]

/-- **One period in front of a good remainder**: the period at `a_(k+1)`, then the good
remainder behind the fork of `a_k`.  That fork is steered by `s` at `a_k` (`k ≥ 1`) or by `c`
at `a_0` (`k = 0`). -/
theorem good_per_step (k : ℕ) (B : Finset (Position 3))
    (hBs : 1 ≤ k → P (sC + sh k) ∈ B) (hBc : k = 0 → P (cC + sh 0) ∈ B)
    (hrest : GoodRoute refSys B (P (forkC + sh k)) (persM k ++ tailM)) :
    GoodRoute refSys B (P (forkC + sh (k + 1)))
      (perPiece.map (toMove (sh (k + 1))) ++ (persM k ++ tailM)) := by
  obtain ⟨C, hC⟩ := persM_tailM_cons k
  rw [hC] at hrest ⊢
  refine Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute.append _ _ (P (forkC + sh k)) _ _ ?_
      hrest
    (by simp [perPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 1) _ _ per_checked_stop
      rw [List.map_append, List.map_singleton, toMove_shift 2 0 _ 0] at h
      rw [if_pos rfl]
      refine Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hBc rfl using 2
      simp only [sh, cC]
      ext <;> simp
    · have h := routeB_sound _ (sh (k + 1)) _ _ per_checked_cont
      rw [List.map_append, List.map_singleton, toMove_shift 3 (-1) _ k] at h
      rw [if_neg hk]
      refine Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hBs (Nat.one_le_iff_ne_zero.mpr hk) using 2
      simp only [sh, sC]
      ext <;> simp <;> ring
  · intro A0 x hx
    rw [perPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    simp only [toMove, sh, forkC]
    congr 1
    ext <;> simp <;> ring

/-- The periods at `a_k, …, a_1`, DSTOP and the gate are a good route behind the fork of `a_k`. -/
theorem good_pers (B : Finset (Position 3)) (hBc : P (cC + sh 0) ∈ B) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ k → P (sC + sh j) ∈ B) →
      GoodRoute refSys B (P (forkC + sh k)) (persM k ++ tailM)
  | 0, _ => by
    have h := routeB_sound [] (sh 0) _ _ stop_checked
    exact Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute.mono (blk_sub (by simp)) _ _ h
  | k + 1, hBs => by
    rw [persM, List.append_assoc]
    exact good_per_step k B (fun hk => hBs k hk (Nat.le_succ k)) (fun _ => hBc)
      (good_pers B hBc k fun j h1 h2 => hBs j h1 (Nat.le_succ_of_le h2))

theorem mem_blockers (k : ℕ) (c : Pt) : P c ∈ blockers k ↔ c ∈ blockersL k := by
  simp only [blockers, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', h⟩
    exact P_injective h ▸ hc'
  · intro h
    exact ⟨c, h, rfl⟩

/-- **Route C′/D′ is a good route of the reference system** behind KONN, against the
blockers, for every entry station `k`. -/
theorem good_route (k : ℕ) : GoodRoute refSys (blockers k) (P (konnC + sh k)) (routeM k) := by
  have hBc : P (cC + sh 0) ∈ blockers k := by
    rw [mem_blockers]; simp [blockersL]
  have hBs : ∀ j : ℕ, 1 ≤ j → j ≤ k → P (sC + sh j) ∈ blockers k := by
    intro j h1 h2
    rw [mem_blockers]
    simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range]
    right; right
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
  have hrest := good_pers (blockers k) hBc k hBs
  obtain ⟨C, hC⟩ := persM_tailM_cons k
  rw [routeM]
  rw [hC] at hrest ⊢
  refine Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute.append _ _ (P (forkC + sh k)) _ _ ?_
      hrest
    (by simp [headPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 0) _ _ head_checked_stop
      rw [List.map_append, List.map_singleton] at h
      rw [if_pos rfl]
      refine Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact hBc
    · have h := routeB_sound _ (sh k) _ _ head_checked_cont
      rw [List.map_append, List.map_singleton] at h
      rw [if_neg hk]
      refine Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact hBs k (Nat.one_le_iff_ne_zero.mpr hk) le_rfl
  · intro A0 x hx
    rw [headPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    rfl

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -3 ≤ c.1 ∧ c.1 ≤ -1 ∧ c.2.2 ≤ 0) ∧
    konnC ∉ headC ∧ cC ∉ headC ∧ sC ∉ headC ∧ (∀ c ∈ headC, c ∉ perC) ∧
    (∀ c ∈ headC, c ∉ tailC) := by
  decide

theorem per_geom : perC.Nodup ∧ ∀ c ∈ perC, -33 ≤ c.1 ∧ c.1 ≤ -1 ∧ 3 ≤ c.2.1 ∧ c.2.2 ≤ 0 ∧
    (c.1 = -33 → c.2.2 = 0) ∧ (c.1 = -1 → c.2.2 = -1) := by
  decide

theorem tail_geom : tailC.Nodup ∧ ∀ c ∈ tailC, c.1 = -1 ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ 2 ∧ c.2.2 = 0 := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem persM_fst : ∀ k, (persM k).map Prod.fst = (persC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [persM, persC, List.map_append, List.map_append, persM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (k : ℕ) : (routeM k).map Prod.fst = (cellsK k).map P := by
  simp only [routeM, cellsK, tailM, List.map_append, persM_fst, List.map_map]
  rfl

theorem mem_persC {c : Pt} : ∀ {k : ℕ}, c ∈ persC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ perC, c = c0 + sh j
  | 0, h => by simp [persC] at h
  | k + 1, h => by
    rw [persC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_persC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

theorem eq_add_sh {c c' : Pt} {k k' : ℕ} (h : c + sh k = c' + sh k') :
    c.1 + 32 * (k : ℤ) = c'.1 + 32 * (k' : ℤ) ∧ c.2.1 = c'.2.1 ∧ c.2.2 = c'.2.2 := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨a', b', z'⟩ := c'
  simp only [sh, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h
  exact ⟨by omega, h.2.1, h.2.2⟩

theorem nodup_shift (l : List Pt) (s : Pt) (h : l.Nodup) : (l.map (· + s)).Nodup :=
  h.map (add_left_injective s)

/-- Two period cells at anchors `k > j` never meet. -/
theorem per_sep {c c' : Pt} (hc : c ∈ perC) (hc' : c' ∈ perC) {j k : ℕ} (hjk : j < k) :
    c + sh k ≠ c' + sh j := by
  intro h
  obtain ⟨e1, -, e3⟩ := eq_add_sh h
  obtain ⟨b1, b2, -, -, b5, -⟩ := per_geom.2 c hc
  obtain ⟨b1', b2', -, -, -, b6'⟩ := per_geom.2 c' hc'
  have hjk' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
  have f1 := b5 (by omega)
  have f2 := b6' (by omega)
  omega

/-- A head cell at anchor `k` never meets a period cell at anchor `j ≤ k`. -/
theorem head_per_sep {h c : Pt} (hh : h ∈ headC) (hc : c ∈ perC) {j k : ℕ} (hjk : j ≤ k) :
    h + sh k ≠ c + sh j := by
  intro he
  rcases Nat.lt_or_ge j k with hjk' | hjk'
  · obtain ⟨e1, -, -⟩ := eq_add_sh he
    obtain ⟨h1, h2, -⟩ := head_geom.2.1 h hh
    obtain ⟨b1, b2, -⟩ := per_geom.2 c hc
    have : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk'
    omega
  · have hjk2 : j = k := le_antisymm hjk hjk'
    subst hjk2
    have := add_right_cancel he
    subst this
    exact head_geom.2.2.2.2.2.1 h hh hc

/-- A head cell never meets a tail cell. -/
theorem head_tail_sep {h t : Pt} (hh : h ∈ headC) (ht : t ∈ tailC) (k : ℕ) :
    h + sh k ≠ t + sh 0 := by
  intro he
  by_cases hk : k = 0
  · subst hk
    have := add_right_cancel he
    subst this
    exact head_geom.2.2.2.2.2.2 h hh ht
  · obtain ⟨e1, -, -⟩ := eq_add_sh he
    obtain ⟨h1, h2, -⟩ := head_geom.2.1 h hh
    obtain ⟨t1, -⟩ := tail_geom.2 t ht
    have : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    push_cast at e1
    omega

/-- A period cell never meets a tail cell. -/
theorem per_tail_sep {c t : Pt} (hc : c ∈ perC) (ht : t ∈ tailC) (j : ℕ) :
    c + sh j ≠ t + sh 0 := by
  intro he
  obtain ⟨-, e2, -⟩ := eq_add_sh he
  obtain ⟨-, -, b3, -⟩ := per_geom.2 c hc
  obtain ⟨-, -, t3, -⟩ := tail_geom.2 t ht
  omega

theorem persC_nodup : ∀ k, (persC k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [persC]
    refine (nodup_shift _ _ per_geom.1).append (persC_nodup k) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj, c', hc', he⟩ := mem_persC hb
    exact per_sep hc hc' (Nat.lt_succ_of_le hj) he

/-- **The route visits distinct cells** (the gate included), for every `k`. -/
theorem cellsK_nodup (k : ℕ) : (cellsK k).Nodup := by
  have hH := nodup_shift _ (sh k) head_geom.1
  have hT := nodup_shift _ (sh 0) tail_geom.1
  have hPT : (persC k ++ tailC.map (· + sh 0)).Nodup := by
    refine (persC_nodup k).append hT ?_
    intro a ha hb
    obtain ⟨j, -, -, c, hc, rfl⟩ := mem_persC ha
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hb
    exact per_tail_sep hc ht j he.symm
  refine hH.append hPT ?_
  intro a ha hb
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, -, hj, c, hc, he⟩ := mem_persC hb
    exact head_per_sep hh hc hj he
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp hb
    exact head_tail_sep hh ht k he.symm

theorem not_mem_blockersL {c : Pt} {k : ℕ} (h1 : c ≠ konnC + sh k) (h2 : c ≠ cC + sh 0)
    (h3 : ∀ j, j < k → sC + sh (j + 1) ≠ c) : c ∉ blockersL k := by
  simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists,
    not_and]
  exact ⟨h1, h2, h3⟩

/-- **No route cell is a blocker**, for every `k`. -/
theorem cellsK_off (k : ℕ) : ∀ c ∈ cellsK k, c ∉ blockersL k := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
    refine not_mem_blockersL (fun he => ?_) (fun he => ?_) (fun j hj he => ?_)
    · exact head_geom.2.2.1 (add_right_cancel he ▸ hh)
    · obtain ⟨e1, e2, e3⟩ := eq_add_sh he
      simp only [cC] at e1 e2 e3
      push_cast at e1
      have hk : (k : ℤ) = 0 := by omega
      have hc0 : h = cC := by
        obtain ⟨x, y, z⟩ := h
        simp only [cC, Prod.mk.injEq]
        simp at e1 e2 e3
        omega
      exact head_geom.2.2.2.1 (hc0 ▸ hh)
    · obtain ⟨e1, e2, e3⟩ := eq_add_sh he
      simp only [sC] at e1 e2 e3
      push_cast at e1
      have hj' : (j : ℤ) < k := by exact_mod_cast hj
      have hc0 : h = sC := by
        obtain ⟨x, y, z⟩ := h
        simp only [sC, Prod.mk.injEq]
        simp at e1 e2 e3
        omega
      exact head_geom.2.2.2.2.1 (hc0 ▸ hh)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := mem_persC hc
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := per_geom.2 c0 hc0
    refine not_mem_blockersL (fun he => ?_) (fun he => ?_) (fun i hi he => ?_)
    · obtain ⟨-, e2, -⟩ := eq_add_sh he
      simp only [konnC] at e2
      omega
    · obtain ⟨e1, e2, e3⟩ := eq_add_sh he
      simp only [cC] at e1 e2 e3
      push_cast at e1
      have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
      have f := b5 (by omega)
      omega
    · obtain ⟨-, e2, -⟩ := eq_add_sh he
      simp only [sC] at e2
      omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨t1, t2, t3, t4⟩ := tail_geom.2 t ht
    refine not_mem_blockersL (fun he => ?_) (fun he => ?_) (fun i hi he => ?_)
    · obtain ⟨-, e2, -⟩ := eq_add_sh he
      simp only [konnC] at e2
      omega
    · obtain ⟨-, e2, -⟩ := eq_add_sh he
      simp only [cC] at e2
      omega
    · obtain ⟨e1, -, -⟩ := eq_add_sh he
      simp only [sC] at e1
      push_cast at e1
      omega

/-- **Route C′/D′ is a checked route of the reference system**: `RouteOK` for the canonical
index, from the blockers occupied, for every entry station `k`. -/
theorem routeOK_ref (k : ℕ) :
    RouteOK refSys (canonicalIndex refSys.tileSet) (blockers k) (routeM k) := by
  refine routeOK_of_good _ _ _ (good_route k) ?_ le_rfl ?_ ?_
  · rw [mem_blockers]; simp [blockersL]
  · rw [routeM_fst]
    exact (cellsK_nodup k).map P_injective
  · intro mv hmv hB
    have : mv.1 ∈ (routeM k).map Prod.fst := List.mem_map_of_mem hmv
    rw [routeM_fst] at this
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp this
    rw [← hce, mem_blockers] at hB
    exact cellsK_off k c hc hB

section Transport

variable {La L' : Type} [DecidableEq La] [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

end Transport

section Joint

variable {L' : Type} [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

theorem routeM_eq (k : ℕ) : routeM k = bodyM k ++ [toMove (sh 0) gateEntry] := by
  simp [routeM, bodyM, tailM]

end Joint

noncomputable section

section Native

open Tile.Simulation Tile.Blocks

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Passes.Choice (Entry)

open Tile.ATAM.R5Service (Macro)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn bstopT)

end Native

end

end Tile.Construction.Return.CdNativeJ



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

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

/-- `rotD frame s` is the direction map of `spellCD frame s`. -/
theorem spellCD_face (frame s : Fin 4) (t : PhysicalTile 3 Port) (e : Direction 3) :
    spellCD frame s t (rotD frame s e) =
      (t e).map (fun g => Tile.Construction.Frames.Frozen.label frame (portName s g)) := by
  simp only [spellCD, Tile.Construction.Frames.Frozen.tile, rotD]
  change Option.map _ (Option.map _ (t ((rhoPow s.val).inverse.rotateDirection
    ((rhoPow frame.val).inverse.rotateDirection ((rhoPow frame.val).rotateDirection
      ((rhoPow s.val).rotateDirection e)))))) = _
  rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
  cases t e <;> rfl

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Return.CdInstalledRepair
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdInstalledRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (Port Role sourceFaces sourceFaces_portFace xp xm yp ym zp zm)

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn startT)

open Tile.Construction.Return.RetNativeJ (fN sideImg sideName rotD fN_face)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.CdNativeJ (RT tileOf konnTile gateTile refSys refStock refSys_tileSet)

open Tile.Construction.Return.CdCoherence (portName spellCD spellCD_face)

open Tile.Construction.Family.AlphabetPresenter (ZStem)

noncomputable section

theorem fCS'_off (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String)
    (t : PhysicalTile 3 Port) (h : t ≠ konnTile) :
    fCS' s g t = Tile.Construction.Family.GateFibre3.fCS s g t := by
  classical
  simp only [fCS', if_neg h]

theorem fCS'_konn (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String) :
    fCS' s g konnTile = konnCarrier s := by
  classical
  simp [fCS']

theorem cprime_xp :
    inventoryTileAt cprimeIn.row xp = some (288 : Fin 290) := by decide +kernel

theorem cprime_xm : inventoryTileAt cprimeIn.row xm = none := by decide +kernel

theorem start_ne_cprime (hstart : StartShape)
    (e : Tile.Construction.Return.Generated.Entry) (he : e ∈ startT) :
    inventoryTileAt e.row ≠ inventoryTileAt cprimeIn.row := by
  intro h
  rcases hstart e he with hp | hm
  · rw [h, cprime_xp] at hp
    cases hp
  · rw [h, cprime_xm] at hm
    cases hm

theorem cprime_ne_ain0 :
    inventoryTileAt cprimeIn.row ≠
      inventoryTileAt Tile.Construction.Return.RoleData.ain0.val := by
  intro h
  have hshape := congrArg (fun t : RawTile => (t xm).isSome) h
  have hain : (inventoryTileAt Tile.Construction.Return.RoleData.ain0.val xm).isSome = true := by
      decide +kernel
  simp only [cprime_xm, hain] at hshape
  cases hshape

/-- A list theorem, proved before specialization to any source list. -/
theorem findIdx_none_of_false {α : Type*} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) → xs.findIdx? p = none
  | [], _ => rfl
  | x :: xs, h => by
      have hx : p x = false := h x List.mem_cons_self
      have ht : xs.findIdx? p = none :=
        findIdx_none_of_false p xs
          (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.findIdx?_cons, hx, ht, Bool.false_eq_true,
        if_false, Option.map_none]

section StartSearch

attribute [local irreducible] Tile.Construction.Return.Generated.startT

open Classical in
theorem cprime_findIdx_none (hstart : StartShape) :
    startT.findIdx?
      (fun e => decide (inventoryTileAt e.row =
        inventoryTileAt cprimeIn.row)) = none := by
  apply findIdx_none_of_false
  intro e he
  simp only [start_ne_cprime hstart e he, decide_false]

/-- The requested bridge, with no reduction of the concrete findIdx?. -/
theorem fS_cprime_eq_fN (hstart : StartShape) (s : Fin 4) :
    fS 2 s (inventoryTileAt cprimeIn.row) =
      fN 2 s (inventoryTileAt cprimeIn.row) := by
  classical
  unfold fS
  rw [cprime_findIdx_none hstart]
  exact if_neg cprime_ne_ain0

end StartSearch

theorem wireName_cd (s : Fin 4) (p : Port) :
    wireName s (.cd p) = portName s p := by
  cases p <;> dsimp only [wireName, baseName, wireBody, portBody, portName]
  all_goals apply String.toList_injective
  all_goals simp only [String.toList_append, List.append_assoc]
  all_goals rfl

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

/-- Replacing a nonempty string by itself. This is the empty-prefix /
empty-tail endpoint used by replace_side0. -/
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

/-- One initial occurrence, with later occurrences excluded by a
character that the pattern has and the tail does not have. -/
theorem replace_prefix_once
    (pat replacement tail : String) (hp : pat ≠ "")
    (c : Char) (hcpat : c ∈ pat.toList) (hctail : c ∉ tail.toList) :
    (pat ++ tail).replace pat replacement = replacement ++ tail := by
  by_cases ht : tail = ""
  · subst tail
    simpa using replace_exact pat replacement hp
  · have heq : (pat ++ tail).toSlice.copy = pat ++ tail := by
      simp
    let q : (pat ++ tail).toSlice.Pos :=
      Slice.Pos.ofEqAppend heq
    have hqsplit : q.Splits pat tail := by
      dsimp [q]
      exact Slice.Pos.splits_ofEqAppend heq
    have hqend : q < (pat ++ tail).toSlice.endPos := by
      have hend := (pat ++ tail).toSlice.splits_endPos
      apply (hqsplit.lt_iff_exists_eq_append hend).2
      exact ⟨tail, ht, by simpa using heq, by simp⟩
    have hmatch :
        IsLongestMatchAt pat (pat ++ tail).toSlice.startPos q := by
      apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨"", tail,
        by simpa using (pat ++ tail).toSlice.splits_startPos,
        by simpa using hqsplit⟩
    have hno :
        ∀ x : (pat ++ tail).toSlice.Pos,
          q ≤ x → x < (pat ++ tail).toSlice.endPos →
          ¬ MatchesAt pat x := by
      intro x hx _ hm
      obtain ⟨pre, post, hxsplit⟩ :=
        ForwardStringSearcher.matchesAt_iff_splits.mp hm
      obtain ⟨middle, _hpre, htail⟩ :=
        (hqsplit.le_iff_exists_eq_append hxsplit).mp hx
      apply hctail
      rw [htail]
      simp only [String.toList_append, List.mem_append]
      exact Or.inr (Or.inl hcpat)
    have hv : IsValidSearchFrom pat (pat ++ tail).toSlice.startPos
        [.matched (pat ++ tail).toSlice.startPos q,
          .rejected q (pat ++ tail).toSlice.endPos] := by
      apply IsValidSearchFrom.matched
      · exact hmatch
      · apply IsValidSearchFrom.mismatched hqend
        · intro x hlo hhi
          exact hno x hlo hhi
        · exact .endPos
    have hsuffix :
        ((pat ++ tail).toSlice.slice! q
          (pat ++ tail).toSlice.endPos).copy = tail := by
      rw [← String.Slice.slice_eq_slice! (h := q.le_endPos),
        String.Slice.slice_endPos]
      exact hqsplit.copy_sliceFrom_eq
    rw [replace_of_certificate (pat ++ tail) pat replacement hp _ hv]
    simp only [output, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, chunk,
      String.append_empty, hsuffix]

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

theorem nat_no_colon (n : Nat) :
    ':' ∉ (toString n).toList := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  intro h
  simpa using
    (Nat.isDigit_of_mem_toDigits
      (b := 10) (n := n) (c := ':') (by omega) (by omega) h)

theorem nat_no_hash (n : Nat) :
    '#' ∉ (toString n).toList := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  intro h
  simpa using
    (Nat.isDigit_of_mem_toDigits
      (b := 10) (n := n) (c := '#') (by omega) (by omega) h)

theorem noChar_append {c : Char} {a b : String}
    (ha : c ∉ a.toList) (hb : c ∉ b.toList) :
    c ∉ (a ++ b).toList := by
  simp only [String.toList_append, List.mem_append, not_or]
  exact ⟨ha, hb⟩

theorem portBody_no_colon (p : Port) :
    ':' ∉ (portBody p).toList := by
  cases p with
  | konn =>
      decide
  | cEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_colon i.val⟩
  | dEntry =>
      decide
  | dCont =>
      decide
  | dStop =>
      decide
  | contEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_colon i.val⟩
  | dGate =>
      decide

theorem portBody_no_hash (p : Port) :
    '#' ∉ (portBody p).toList := by
  cases p with
  | konn =>
      decide
  | cEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_hash i.val⟩
  | dEntry =>
      decide
  | dCont =>
      decide
  | dStop =>
      decide
  | contEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_hash i.val⟩
  | dGate =>
      decide

theorem wireBody_no_colon (w : Wire) :
    ':' ∉ (wireBody w).toList := by
  cases w with
  | cd p =>
      simpa [wireBody] using portBody_no_colon p
  | bstop =>
      decide

theorem wireBody_no_hash (w : Wire) :
    '#' ∉ (wireBody w).toList := by
  cases w with
  | cd p =>
      simpa [wireBody] using portBody_no_hash p
  | bstop =>
      decide

theorem baseName_no_hash (w : Wire) :
    '#' ∉ (baseName w).toList := by
  unfold baseName
  exact noChar_append
    (noChar_append (by decide) (wireBody_no_hash w))
    (by decide)

/-- The fixed literal concatenation is discharged once, rather than once
per wire. -/
theorem ret_prefix_join :
    ("c43-r1-" : String) ++ "ret[" = "c43-r1-ret[" := by
  decide

/-- Generic RET stripping. The sole body hypothesis is syntactic:
the body contains no colon. In particular it therefore cannot contain a
second occurrence of "c43-r1-RET:". -/
theorem strip_ret (body : String)
    (hb : ':' ∉ body.toList) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))) =
      "c43-r1-ret[" ++ body ++ "]" := by
  have hprb :
      "c43-r1-RET:" ++ ("ret[" ++ (body ++ "]")) ≠
        "c43-r1-PRB:win-climb[in]" := by
    intro h
    have h' := congrArg String.toList h
    simpa [String.toList_append] using h'
  have htail :
      ':' ∉ ("ret[" ++ (body ++ "]")).toList :=
    noChar_append (by decide)
      (noChar_append hb (by decide))
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg hprb]
  calc
    ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).replace
        "c43-r1-RET:" "c43-r1-" =
      "c43-r1-" ++ ("ret[" ++ (body ++ "]")) :=
        replace_prefix_once
          "c43-r1-RET:" "c43-r1-"
          ("ret[" ++ (body ++ "]"))
          (by decide) ':' (by decide) htail
    _ = ("c43-r1-" ++ "ret[") ++ (body ++ "]") := by
      rw [← String.append_assoc]
    _ = "c43-r1-ret[" ++ (body ++ "]") := by
      rw [ret_prefix_join]
    _ = "c43-r1-ret[" ++ body ++ "]" := by
      rw [← String.append_assoc]

/-- No case split at all: rawName is a RET spelling by construction,
and wireBody_no_colon is structural. -/
theorem strip_rawName (w : Wire) :
    Tile.Construction.Return.SourceDecomposition.stripDriver (rawName w) = baseName w := by
  change Tile.Construction.Return.SourceDecomposition.stripDriver
      ("c43-r1-RET:" ++ ("ret[" ++ (wireBody w ++ "]"))) =
    baseName w
  rw [strip_ret (wireBody w) (wireBody_no_colon w)]
  rfl

/-- Again no wire enumeration. The generic terminal theorem is
instantiated with the structural fact that baseName w contains no '#'. -/
theorem replace_side_wire (w : Wire) (replacement : String) :
    (zeroName w).replace "#side0" replacement =
      baseName w ++ replacement := by
  change (baseName w ++ "#side0").replace "#side0" replacement =
    baseName w ++ replacement
  exact replace_side0 (baseName w) replacement (baseName_no_hash w)

end TextCertificates

theorem sideName_zeroName (s : Fin 4) (w : Wire) :
    sideName s (zeroName w) = wireName s w := by
  by_cases hs : s = 0
  · subst s
    simp only [sideName, zeroName, wireName, String.append_assoc]
    rfl
  · simp only [sideName, if_neg hs, Tile.Construction.Return.Side.sideLabel,
      replace_side_wire, wireName, String.append_assoc]

theorem lift_comp {A B C : Type} (f : A → B) (g : B → C)
    (t : PhysicalTile 3 A) :
    GlueLift.liftTile g (GlueLift.liftTile f t) =
      GlueLift.liftTile (g ∘ f) t := by
  funext d
  simp only [GlueLift.liftTile_apply, Option.map_map]

/-- Transport a source-face identity through the repaired label spelling. -/
theorem repaired_of_source {t : RawTile} {v : PhysicalTile 3 Wire}
    (h : GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName t =
      GlueLift.liftTile rawName v) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName t =
      GlueLift.liftTile zeroName v := by
  have hh := congrArg (GlueLift.liftTile repairText) h
  rw [lift_comp, lift_comp] at hh
  have hp : repairText ∘ rawName = zeroName := by
    funext w
    simp only [Function.comp_apply, repairText, strip_rawName, zeroName]
  change GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName t =
    GlueLift.liftTile (repairText ∘ rawName) v at hh
  rw [hp] at hh
  exact hh

theorem rotD_surjective (frame s : Fin 4) :
    Function.Surjective (rotD frame s) := by
  intro d
  refine ⟨(Tile.Construction.Native.QT.rhoPow s.val).inverse.rotateDirection
    ((Tile.Construction.Native.QT.rhoPow frame.val).inverse.rotateDirection d), ?_⟩
  simp only [rotD, QuarterTurn.rotateDirection_inverse_right]

theorem spellWire_face (frame s : Fin 4) (t : PhysicalTile 3 Wire)
    (e : Direction 3) :
    spellWire frame s t (rotD frame s e) =
      (t e).map (fun w => Tile.Construction.Frames.Frozen.label frame (wireName s w)) := by
  simp only [spellWire, Tile.Construction.Frames.Frozen.tile, rotD]
  change Option.map _ (Option.map _
    (t ((Tile.Construction.Native.QT.rhoPow s.val).inverse.rotateDirection
      ((Tile.Construction.Native.QT.rhoPow frame.val).inverse.rotateDirection
        ((Tile.Construction.Native.QT.rhoPow frame.val).rotateDirection
          ((Tile.Construction.Native.QT.rhoPow s.val).rotateDirection e)))))) = _
  rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
  cases t e <;> rfl

theorem spellWire_cd (frame s : Fin 4) (t : PhysicalTile 3 Port) :
    spellWire frame s (GlueLift.liftTile Wire.cd t) = spellCD frame s t := by
  funext d
  obtain ⟨e, rfl⟩ := rotD_surjective frame s d
  rw [spellWire_face, spellCD_face]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def, wireName_cd]

theorem fN_eq_spellWire_of_source (frame s : Fin 4)
    {t : RawTile} {v : PhysicalTile 3 Wire}
    (h : GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName t =
      GlueLift.liftTile rawName v) :
    fN frame s t = spellWire frame s v := by
  funext d
  obtain ⟨e, rfl⟩ := rotD_surjective frame s d
  rw [fN_face, spellWire_face]
  have hr := congrFun (repaired_of_source h) e
  simp only [GlueLift.liftTile_apply] at hr
  have hh := congrArg
    (Option.map (fun a => Tile.Construction.Frames.Frozen.label frame (sideName s a))) hr
  simpa only [Option.map_map, Function.comp_def, sideName_zeroName] using hh

/-- Each role is registered by six explicit projections of its named row.
    No decision procedure is applied to a table or stock. -/
theorem row_source_role (r : Role) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName
        (inventoryTileAt (roleRow r).val) =
      GlueLift.liftTile rawName (roleWire r) := by
  cases r with
  | c i =>
      fin_cases i <;> funext d <;> rcases d with ⟨a, sign⟩ <;>
        fin_cases a <;> cases sign <;> decide +kernel
  | fork =>
      funext d
      rcases d with ⟨a, sign⟩
      fin_cases a <;> cases sign <;> decide +kernel
  | cont i =>
      fin_cases i <;> funext d <;> rcases d with ⟨a, sign⟩ <;>
        fin_cases a <;> cases sign <;> decide +kernel
  | stop =>
      funext d
      rcases d with ⟨a, sign⟩
      fin_cases a <;> cases sign <;> decide +kernel

theorem row_source_konn :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName
        (inventoryTileAt row299.val) =
      GlueLift.liftTile rawName konnSource := by
  funext d
  rcases d with ⟨a, sign⟩
  fin_cases a <;> cases sign <;> decide +kernel

theorem fN_role (frame s : Fin 4) (r : Role) :
    fN frame s (inventoryTileAt (roleRow r).val) =
      spellCD frame s (sourceFaces r) := by
  rw [fN_eq_spellWire_of_source frame s (row_source_role r)]
  exact spellWire_cd frame s (sourceFaces r)

theorem fN_cprime (frame s : Fin 4) :
    fN frame s (inventoryTileAt cprimeIn.row) =
      spellCD frame s (sourceFaces (.c 0)) :=
  fN_role frame s (.c 0)

theorem sourceTile?_some (i : Fin 305) :
    Tile.Construction.Return.SourceDecomposition.sourceTile? i = some (inventoryTileAt i.val) := by
  have hi : i.val < Tile.Construction.Return.Generated.tileRows.length := by
    rw [Tile.Construction.Return.Generated.tileRows_length]
    exact i.isLt
  unfold Tile.Construction.Return.SourceDecomposition.sourceTile?
  rw [List.getElem?_eq_getElem hi, Option.map_some,
    Tile.Construction.Return.Generated.inventoryTileAt_eq_get i.val hi]

theorem repairTile?_some (i : Fin 305) :
    Tile.Construction.Return.SourceDecomposition.repairTile? i =
      some (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
          (inventoryTileAt i.val)) := by
  rw [Tile.Construction.Return.SourceDecomposition.repairTile?, sourceTile?_some, Option.map_some]

theorem repaired_mem_list (xs : List (Fin 305)) (i : Fin 305) (hi : i ∈ xs) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt i.val) ∈
      (Tile.Construction.Family.Family.ofList (xs.filterMap
          Tile.Construction.Return.SourceDecomposition.repairTile?)).stock := by
  rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset, List.mem_filterMap]
  exact ⟨i, hi, repairTile?_some i⟩

theorem roleRow_registered (r : Role) :
    roleRow r ∈ Tile.Construction.Return.RoleData.realC ∨ roleRow r ∈
        Tile.Construction.Return.RoleData.realD := by
  cases r with
  | cont i =>
      right
      fin_cases i <;> decide +kernel
  | c i =>
      -- the thirteen `C` rows lie in the repaired `C` spans
      have hc : ∀ i : Fin 13, cRow i ∈ Tile.Construction.Return.RoleData.realC := by decide +kernel
      exact Or.inl (hc i)
  | fork =>
      have hf : (143 : Fin 305) ∈ Tile.Construction.Return.RoleData.realD := by decide +kernel
      exact Or.inr hf
  | stop =>
      have hs : (142 : Fin 305) ∈ Tile.Construction.Return.RoleData.realD := by decide +kernel
      exact Or.inr hs

theorem repaired_role_mem (r : Role) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt (roleRow r).val) ∈
      Tile.Construction.Return.SourceDecomposition.repair194.stock := by
  apply (Tile.Construction.Return.SourceDecomposition.repair_mem_iff _).mpr
  rcases roleRow_registered r with hC | hD
  · exact Or.inr (Or.inl (repaired_mem_list _ _ hC))
  · exact Or.inr (Or.inr (repaired_mem_list _ _ hD))

theorem repaired_konn_mem :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt row299.val) ∈
      Tile.Construction.Return.SourceDecomposition.repair194.stock := by
  have hr : row299 ∈ Tile.Construction.Return.RoleData.walk11Continuation := by
    simp [row299, Tile.Construction.Return.RoleData.walk11Continuation,
        Tile.Construction.Return.RoleData.emitRepair,
      Tile.Construction.Return.RoleData.walkSpans,
          Tile.Construction.Return.RoleData.RepairSpan.rows]
  have hm := repaired_mem_list _ _ hr
  have hn :
      some (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
          (inventoryTileAt row299.val)) ≠
        Tile.Construction.Return.SourceDecomposition.retAin0? := by
    rw [Tile.Construction.Return.SourceDecomposition.retAin0?, repairTile?_some]
    intro h
    have he := congrArg (fun t : PhysicalTile 3 String => (t zm).isSome)
      (Option.some.inj h)
    -- The two `zm` faces are closed facts checked by the kernel (the original `change true =
    -- false at he` made the elaborator evaluate both tiles).
    have h1 : ((GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt row299.val))
        zm).isSome = true := by decide +kernel
    have h2 : ((GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt Tile.Construction.Return.RoleData.ain0.val)) zm).isSome = false := by
            decide +kernel
    simp only [h1, h2] at he
    cases he
  exact (Tile.Construction.Return.SourceDecomposition.repair_mem_iff _).mpr (Or.inl ⟨hm, hn⟩)

theorem role_ne_konn (r : Role) : sourceFaces r ≠ konnTile := by
  intro h
  have hf : sourceFaces r xm = some .konn := by rw [h]; rfl
  have hd := sourceFaces_portFace r xm .konn hf
  change (xm : Direction 3) = xp at hd
  cases hd

theorem role_ne_gate (r : Role) : sourceFaces r ≠ gateTile := by
  intro h
  have hf : sourceFaces r yp = some .dGate := by rw [h]; rfl
  have hd := sourceFaces_portFace r yp .dGate hf
  change (yp : Direction 3) = ym at hd
  cases hd

theorem gate_ne_konn : gateTile ≠ konnTile := by
  intro h
  have hf := congrFun h xm
  change (none : Option Port) = some .konn at hf
  cases hf

theorem fCS'_role (hstart : StartShape) (s : Fin 4) (r : Role) :
    fCS' s (spellCD 2 s) (sourceFaces r) = spellCD 2 s (sourceFaces r) := by
  classical
  rw [fCS'_off s (spellCD 2 s) _ (role_ne_konn r)]
  unfold Tile.Construction.Family.GateFibre3.fCS
  by_cases h0 : sourceFaces r = sourceFaces (.c 0)
  · rw [if_pos h0, fS_cprime_eq_fN hstart, fN_cprime, ← h0]
  · rw [if_neg h0, if_neg (role_ne_gate r)]

theorem fCS'_gate (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String) :
    fCS' s g gateTile = Tile.Construction.Frames.FrozenBgateSides.key s 2 := by
  classical
  rw [fCS'_off s g _ gate_ne_konn]
  simp only [Tile.Construction.Family.GateFibre3.fCS, if_neg (Ne.symm (role_ne_gate (.c 0))),
      if_true]

/-- The fifty typed C′/D′ roles cannot be any of the six removed P5
terminal-fork keys. This finite check reads only their literal physical faces,
not the installed catalog. -/
theorem spellCD_role_not_delete6 (s : Fin 4) (r : Role) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (spellCD 2 s (sourceFaces r)) := by
  fin_cases s <;> revert r <;> decide +kernel

/-- The repaired RET row used for KONN survives the P5 key replacement. -/
theorem konnCarrier_not_delete6 (s : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (konnCarrier s) := by
  have hz : rotD 2 s zm = zm := by fin_cases s <;> rfl
  have hnon : konnCarrier s zm ≠ none := by
    rw [← hz, konnCarrier, fN_eq_spellWire_of_source 2 s row_source_konn,
      spellWire_face]
    change some _ ≠ none
    intro h
    cases h
  intro hd
  obtain ⟨j, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have ho : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p zm = none := by
    fin_cases j <;> cases p <;> rfl
  exact hnon ((congrArg (fun t : PhysicalTile 3 String => t zm) he).trans ho)

/-- The side gate's concrete faces distinguish it from the removed forks. -/
theorem sideGate_not_delete6 (s : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Frames.FrozenBgateSides.key s 2) := by
  fin_cases s <;> decide +kernel

/-- The same reference-tile split as native_rt_installed supplies physical
key preservation without a new premise on the public installation theorem. -/
theorem native_rt_not_delete6 (hstart : StartShape) (s : Fin 4) (a : RT) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (fCS' s (spellCD 2 s) (tileOf a)) := by
  cases a with
  | role r =>
      rw [show tileOf (.role r) = sourceFaces r from rfl, fCS'_role hstart]
      exact spellCD_role_not_delete6 s r
  | konn =>
      rw [show tileOf .konn = konnTile from rfl, fCS'_konn]
      exact konnCarrier_not_delete6 s
  | gate =>
      rw [show tileOf .gate = gateTile from rfl, fCS'_gate]
      exact sideGate_not_delete6 s

end

end Tile.Construction.Return.CdInstalledRepair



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

end Tile.Construction.Return.RetRows



end

-- source: Tile.Construction.Native.CD
section

set_option autoImplicit false

namespace Tile.Construction.Native.CD

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (xm sourceFaces)

open Tile.Construction.Return.Generated (inventoryTileAt startT)

open Tile.Construction.Return.CdNativeJ (konnTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The RACE55 `start k` tile is a serial tile entering at `sIn k` and leaving at `sOut k`: for
`k < 42` neither port is `+x`, and for `k ≥ 42` the exit port is `-x`. -/
theorem start_tile_shape (k : Fin 92) :
    Tile.Construction.Race.Race55Source.nativeTile (.start k)
        Tile.Construction.Race.Race55Source.xp = none ∨
      (Tile.Construction.Race.Race55Source.nativeTile (.start k)
          Tile.Construction.Race.Race55Source.xm).isSome = true := by
  by_cases hk : k.val < 42
  · left
    have hi : Tile.Construction.Race.Race55Source.sIn k ≠
        Tile.Construction.Race.Race55Source.xp := by
      unfold Tile.Construction.Race.Race55Source.sIn
      split_ifs with h1 h2
      · decide
      · decide
      · exfalso
        omega
    have ho : Tile.Construction.Race.Race55Source.sOut k ≠
        Tile.Construction.Race.Race55Source.xp := by
      unfold Tile.Construction.Race.Race55Source.sOut
      rw [if_pos hk]
      split_ifs with h1
      · decide
      · decide
    change Tile.Construction.Race.Race55Source.serial (Tile.Construction.Race.Race55Source.sIn k)
        (Tile.Construction.Race.Race55Source.sOut k)
      (Tile.Construction.Race.Race55Source.sInLabel k)
          (Tile.Construction.Race.Race55Source.sOutLabel k) Tile.Construction.Race.Race55Source.xp =
          none
    simp only [Tile.Construction.Race.Race55Source.serial]
    rw [if_neg (Ne.symm hi), if_neg (Ne.symm ho)]
  · right
    have ho : Tile.Construction.Race.Race55Source.sOut k =
        Tile.Construction.Race.Race55Source.xm := by
      unfold Tile.Construction.Race.Race55Source.sOut
      rw [if_neg (show ¬ k.val < 11 by omega), if_neg hk]
    change (Tile.Construction.Race.Race55Source.serial (Tile.Construction.Race.Race55Source.sIn k)
        (Tile.Construction.Race.Race55Source.sOut k)
      (Tile.Construction.Race.Race55Source.sInLabel k)
          (Tile.Construction.Race.Race55Source.sOutLabel k)
          Tile.Construction.Race.Race55Source.xm).isSome = true
    simp only [Tile.Construction.Race.Race55Source.serial]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd ho.symm h2

/-- Every RET_START row has a blank `+x` face or a nonblank `-x` face: the rows are the coded
RACE55 `start k` tiles (`Tile.Construction.Return.RetRows.start_faces`), whose shape is
`start_tile_shape`. -/
theorem start_shape92 : Tile.Construction.Return.CdInstalledRepair.StartShape := by
  unfold Tile.Construction.Return.CdInstalledRepair.StartShape
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hi' : i < 92 := by
    rw [Tile.Construction.Return.RetRows.startT_length] at hi
    exact hi
  have hrow : (startT[i]'hi).row = Tile.Construction.Return.RetRows.startRow ⟨i, hi'⟩ := by
    rw [Tile.Construction.Return.RetRows.startRow_eq]
  rw [hrow, Tile.Construction.Return.RetRows.start_faces,
      Tile.Construction.Return.RetRows.start_faces, Option.isSome_map]
  rcases start_tile_shape ⟨i, hi'⟩ with h | h
  · exact Or.inl ((congrArg (Option.map Tile.Construction.Return.RetRows.code) h).trans rfl)
  · exact Or.inr h

end

end Tile.Construction.Native.CD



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

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

/-- **The installed CBP data are good**: even data by its route certificate, odd data
through the elbow rewrite. -/
theorem cbp_good (side : Fin 4) (odd : Bool) : Good (cbpData side odd) := by
  unfold cbpData
  cases odd with
  | false => exact good_of_wf (even_wf side)
  | true => exact good_elbow (odd_wf side)

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Intake.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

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

theorem serial_cover (di do_ : Direction 3) (li lo :
    Tile.Construction.Race.Race55Source.BaseLabel) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Race.Race55Source.serial di do_ li lo) := by
  refine ⟨di,do_,fun e he => ?_⟩
  unfold Tile.Construction.Race.Race55Source.serial at he
  by_cases h1 : e = di
  · exact Or.inl h1
  · by_cases h2 : e = do_
    · exact Or.inr h2
    · simp [h1,h2] at he

theorem native_cover (r : Tile.Construction.Race.Race55Source.Role) (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Race.Race55Source.nativeTile r) := by
  cases r with
  | fork p => exact absurd rfl (hr p)
  | apex p k => exact serial_cover _ _ _ _
  | claim => exact serial_cover _ _ _ _
  | start k => exact serial_cover _ _ _ _
  | ain0 => exact serial_cover _ _ _ _

theorem race_face (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role) (d : Direction 3) :
    Tile.Construction.Race.Race55Source.stringFamily.gen (s,r) d =
      (Tile.Construction.Race.Race55Source.nativeTile r ((Tile.Construction.Race.Race55Source.rot
          s).symm d)).map
        (fun g => Tile.Construction.Race.Race55Source.spell (s,g)) := by
  simp [Tile.Construction.Race.Race55Source.stringFamily, Tile.Construction.Family.Family.lift,
      Tile.Construction.Family.Family.map, GlueLift.liftTile_apply,
    Tile.Construction.Race.Race55Source.typedFamily, Tile.Construction.Race.Race55Source.typedTile,
        Option.map_map, Function.comp_def]

theorem race_cover (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
          (s,r))) := by
  obtain ⟨a,b,h⟩ := native_cover r hr
  refine ⟨Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (2 : Fin 4).val)
      (Tile.Construction.Race.Race55Source.rot s a),
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (2 : Fin 4).val) (Tile.Construction.Race.Race55Source.rot s b),fun e he => ?_⟩
  rw [Tile.Construction.Frames.Frozen.tile_apply,race_face] at he
  have he' : Tile.Construction.Race.Race55Source.nativeTile r
      ((Tile.Construction.Race.Race55Source.rot s).symm
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          (2 : Fin 4).val)).symm e)) ≠ none := by
    intro hn
    rw [hn] at he
    exact he rfl
  rcases h _ he' with h' | h'
  · left
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq] at h'
    exact h'
  · right
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq] at h'
    exact h'

theorem race_mem (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
        (s,r)) ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.race55 2)).stock := by
  have hs := Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Race.Race55Source.stringFamily (s,r)
  have hf := Tile.Construction.Frames.Frozen.mem_stock_image (j := (2 : Fin 4)) hs
  change _ ∈ (if (2 : Fin 4).val = 0 then Tile.Construction.Race.Race55Source.stringFamily
    else Tile.Construction.Frames.Frozen.family 2
            Tile.Construction.Race.Race55Source.stringFamily).stock
  simpa using hf

/-- **A serial RACE55 role of frame 2 is a U* tile.** -/
theorem race_mem_star (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
        (s,r)) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfix : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
      (s,r))) =
      Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
          (s,r)) :=
    Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _ fun k p he =>
      Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three k p)
        (he ▸ race_cover s r hr)
  rw [← hfix]
  exact seam_mem_star (f := .race55 2) trivial (race_mem s r)

theorem claim_mem_star (c : ReceiverContext code) :
    c.claimTile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  race_mem_star _ _ (fun _ h => by cases h)

end

end Tile.Construction.Intake.Stock



end

-- source: Tile.Construction.Intake.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Chain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem strength_pos (l : String) : 0 < (simulator code hcode hseed).glue.strength l := by
  have h := Tile.Construction.Platform.Platform.glue_positive l
  rw [show (simulator code hcode hseed).glue = Tile.Construction.Platform.TileNumbering.glue from
    Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []]
  exact h

end

end Tile.Construction.Intake.Chain



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem map_get_comp {α β : Type} (l : List α) (f : Fin l.length → β) (g : β → α)
    (hf : ∀ i, g (f i) = l.get i) : ((List.finRange l.length).map f).map g = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hf]
    rfl

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

end

end Tile.Construction.Intake.Sites



end

-- source: Tile.Construction.Progress.CaseEntrySf
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySf

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem rolesThroughTake_scriptRole {c : ReceiverContext code}
    (P : SfPlan (hcode := hcode) (hseed := hseed) c) :
    ∀ r ∈ rolesThroughTake P.take, ScriptRole hcode hseed c r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj.2
    simpa only [ScriptRole, prefixStation] using P.take_role
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    simpa only [ScriptRole, currentStation] using P.take_role

/-- A positive finite range starts at zero. -/
theorem finRange_first {n : Nat} (hn : 0 < n) :
    ∃ (j : Fin n) (rest : List (Fin n)), List.finRange n = j :: rest ∧ j.val = 0 := by
  cases n with
  | zero => omega
  | succ n => exact ⟨0, (List.finRange n).map Fin.succ, List.finRange_succ, rfl⟩

/-- The prospective role list begins with column zero, slot zero. -/
theorem rolesThroughTake_first (take : SelectStationRole) (hcol : 0 < take.column.val) :
    ∃ (r : SelectStationRole) (rest : List SelectStationRole),
      rolesThroughTake take = r :: rest ∧ r.column.val = 0 ∧ r.slot.val = 0 := by
  obtain ⟨j,js,hjs,hj⟩ := finRange_first hcol
  let tr := prefixColumn take j.val j.isLt
  have hn : 0 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      tr.row.b tr.row.bp).length := by
    obtain ⟨y,hy,-⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good take.side take.odd).head
      tr.row.b tr.row.bp
    by_contra h
    have he : (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
        tr.row.b tr.row.bp = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he] at hy
    simp only [List.head?_nil, reduceCtorEq] at hy
  obtain ⟨i,is,his,hi⟩ := finRange_first hn
  refine ⟨prefixStation take j.val j.isLt i,
    is.map (prefixStation take j.val j.isLt) ++
      (js.flatMap (priorColumnRoles take) ++ currentColumnRoles take), ?_, hj, hi⟩
  simp only [rolesThroughTake, hjs, List.flatMap_cons, priorColumnRoles, tr, his,
    List.map_cons, List.cons_append, List.append_assoc]

end

end Tile.Construction.Progress.CaseEntrySf



end

-- source: Tile.Construction.Intake.PreEntryScript
section

set_option autoImplicit false

namespace Tile.Construction.Intake.PreEntryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseClaimNoEntry

open Tile.Gadgets.CertifiedRouteFromRouteOK

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Shared installed labels give the positive simulator bond required by a script. -/
theorem shared_link {a b : PhysicalMove 3 String} (h : Shared a b) :
    Tile.Construction.Intake.Chain.Link hcode hseed a b := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  refine ⟨e, hp, (GluePhysics.bond_pos_iff _ _ _).mpr ?_⟩
  exact ⟨l, hl, hr, Tile.Construction.Intake.Chain.strength_pos l⟩

/-- Every CD route tile is a member of the small reference stock. -/
theorem cd_reference_mem (k : Nat) :
    ∀ a ∈ Tile.Construction.Return.CdNativeJ.routeM k, a.2 ∈
        Tile.Construction.Return.CdNativeJ.refSys.tileSet := by
  let first := Tile.Construction.Return.CdNativeJ.toMove (Tile.Construction.Return.CdNativeJ.sh k)
    (((-3, -4, -2) : Tile.Construction.Passes.Out.BtermLiftJ.Pt), .role (.c 0))
  obtain ⟨rest, hr⟩ : ∃ rest, Tile.Construction.Return.CdNativeJ.routeM k = first :: rest := by
    unfold Tile.Construction.Return.CdNativeJ.routeM
    rw [Tile.Construction.Return.CdNativeJ.headPiece_cons]
    exact ⟨_, rfl⟩
  have hc := Tile.Construction.Return.CdNativeJ.routeOK_ref k
  rw [hr] at hc
  exact fun a ha => routeOK_tiles_mem Tile.Construction.Return.CdNativeJ.refSys
    (canonicalIndex Tile.Construction.Return.CdNativeJ.refSys.tileSet) (canonicalIndex_checkB _) _
        first rest
    (Tile.Construction.Return.CdNativeJ.tileOf_mem (.role (.c 0))) hc a (by rwa [← hr])

theorem cd_moves_eq (c : ReceiverContext code) :
    c.cdMoves hcode hseed = (Tile.Construction.Return.CdNativeJ.routeM c.cdWidth).map fun a =>
      (c.cdPlace hcode hseed a.1, Tile.Construction.Native.BoardS.nativeCd c.side a.2) := by
  rw [ReceiverContext.cdMoves, Tile.Construction.Return.CdNativeJ.cdFullJ]
  simp only [Tile.Construction.Return.CdNativeJ.cdSchedJ, List.map_append, List.map_map,
      List.map_cons,
    List.map_nil, Function.comp_def]
  rw [Tile.Construction.Return.CdNativeJ.routeM_eq, List.map_append]
  simp only [Tile.Construction.Return.CdNativeJ.routeJ, Tile.Construction.Return.CdNativeJ.gateJ,
      List.map_map]
  rfl

/-- The aggregate seam map changes only the six deleted keys. -/
theorem seam_fixed_of_keep (t : PhysicalTile 3 String)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t) :
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t = t := by
  have hn : ∀ (j : Fin 4), j ≠ 2 → ∀ p, t ≠
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
    intro j hj p ht
    exact hkeep ((Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mpr ⟨j, p, hj, ht⟩)
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
  rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepair_of_ne 3 t (hn 3 (by decide) true)
      (hn 3 (by decide) false),
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepair_of_ne 1 t (hn 1 (by decide) true)
        (hn 1 (by decide) false),
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepair_of_ne 0 t (hn 0 (by decide) true)
        (hn 0 (by decide) false)]

/-- A retained non-F source-family tile survives both installed repairs. -/
theorem family_mem_star {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {t : PhysicalTile 3 String} (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have h := Tile.Construction.Intake.Stock.seam_mem_star hf ht
  rw [seam_fixed_of_keep t hkeep] at h
  exact h

/-- Repaired RET source tiles remain in their non-F RET or RET_SIDE family. -/
theorem repaired_mem_star (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Return.SourceDecomposition.repair194.stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Return.RetNativeJ.sideImg s t))) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Return.RetNativeJ.sideImg s t) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  classical
  by_cases hs : s = 0
  · subst s
    apply family_mem_star (f := .ret 2) trivial _ hkeep
    change Tile.Construction.Frames.Frozen.tile 2 t ∈ (Tile.Construction.Return.Side.retFamily
        2).stock
    rw [Tile.Construction.Return.Side.frameStockCert.ret]
    apply Finset.mem_image_of_mem
    rw [Tile.Construction.Return.SourceDecomposition.base_stock]
    exact Finset.mem_union_right _ ht
  · have hs0 : s.val ≠ 0 := fun h => hs (Fin.ext h)
    let k : Fin 3 := ⟨s.val - 1, by omega⟩
    have hk : Tile.Construction.Return.Side.sideOfId k = s := by
      apply Fin.ext
      change (s.val - 1) + 1 = s.val
      omega
    apply family_mem_star (f := .retSide k 2) trivial _ hkeep
    change Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Return.RetNativeJ.sideImg s
        t) ∈
      (Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId k) 2).stock
    rw [hk]
    apply (Tile.Construction.Return.Side.sideFamily_mem_iff s 2 _).mpr
    exact ⟨t, ht, by simp only [Tile.Construction.Return.RetNativeJ.sideImg, if_neg hs]⟩

/-- The actual BOARD CD renderer retains its native role, KONN and gate tiles. -/
theorem cd_rt_stock (s : Fin 4) (a : Tile.Construction.Return.CdNativeJ.RT) :
    Tile.Construction.Native.BoardS.nativeCd s (Tile.Construction.Return.CdNativeJ.tileOf a) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hkeep := Tile.Construction.Return.CdInstalledRepair.native_rt_not_delete6
      Tile.Construction.Native.CD.start_shape92 s a
  rw [Tile.Construction.Native.CD.nativeCd_eq_repaired]
  cases a with
  | role r =>
    change Tile.Construction.Return.CdInstalledRepair.fCS' s
        (Tile.Construction.Return.CdCoherence.spellCD 2 s)
      (Tile.Construction.Labels.CDprime.sourceFaces r) ∈ _
    change ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s)
        (Tile.Construction.Labels.CDprime.sourceFaces r)) at hkeep
    rw [Tile.Construction.Return.CdInstalledRepair.fCS'_role
        Tile.Construction.Native.CD.start_shape92,
      ← Tile.Construction.Return.CdInstalledRepair.fN_role] at hkeep ⊢
    exact repaired_mem_star s _ (Tile.Construction.Return.CdInstalledRepair.repaired_role_mem r)
        hkeep
  | konn =>
    change Tile.Construction.Return.CdInstalledRepair.fCS' s
        (Tile.Construction.Return.CdCoherence.spellCD 2 s)
        Tile.Construction.Return.CdNativeJ.konnTile ∈ _
    change ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s)
          Tile.Construction.Return.CdNativeJ.konnTile) at hkeep
    rw [Tile.Construction.Return.CdInstalledRepair.fCS'_konn] at hkeep ⊢
    exact repaired_mem_star s _ Tile.Construction.Return.CdInstalledRepair.repaired_konn_mem hkeep
  | gate =>
    change Tile.Construction.Return.CdInstalledRepair.fCS' s
        (Tile.Construction.Return.CdCoherence.spellCD 2 s)
        Tile.Construction.Return.CdNativeJ.gateTile ∈ _
    change ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s)
          Tile.Construction.Return.CdNativeJ.gateTile) at hkeep
    rw [Tile.Construction.Return.CdInstalledRepair.fCS'_gate] at hkeep ⊢
    apply family_mem_star (f := .bgateSide s 2) trivial _ hkeep
    change Tile.Construction.Frames.FrozenBgateSides.key s 2 ∈
        (Tile.Construction.Frames.FrozenBgateSides.family s 2).stock
    rw [Tile.Construction.Frames.FrozenBgateSides.stock_family]
    exact Finset.mem_singleton_self _

theorem cd_moves_stock (c : ReceiverContext code) :
    ∀ a ∈ c.cdMoves hcode hseed, a.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro a ha
  rw [cd_moves_eq] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hm := cd_reference_mem c.cdWidth b hb
  change b.2 ∈ (Finset.univ : Finset Tile.Construction.Return.CdNativeJ.RT).image
      Tile.Construction.Return.CdNativeJ.tileOf at hm
  obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
  rw [← hr]
  exact cd_rt_stock c.side r

/-- Normalize the existing role list to its actual physical source schedules. -/
theorem script_eq (c : ReceiverContext code) (lu : SelectStationRole) :
    preEntryScript hcode hseed c lu = (c.centre hcode hseed, c.claimTile) ::
      (c.retMoves hcode hseed ++ c.cdMoves hcode hseed ++ [(lu.position, lu.tile)]) := by
  unfold preEntryScript preEntryRoles
  simp only [List.map_cons, List.map_append]
  rw [Tile.Construction.Intake.Sites.map_get_comp (c.retMoves hcode hseed)
    (fun i => ReceiverRole.ret i) ReceiverRole.move (fun _ => rfl),
    Tile.Construction.Intake.Sites.map_get_comp (c.cdMoves hcode hseed)
    (fun i => ReceiverRole.cd i) ReceiverRole.move (fun _ => rfl)]
  rfl

theorem script_stock (c : ReceiverContext code) (lu : SelectStationRole) :
    ∀ a ∈ preEntryScript hcode hseed c lu,
      a.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro a ha
  rw [script_eq] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Tile.Construction.Intake.Stock.claim_mem_star c
  · rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact ret_moves_stock c a ha
      · exact cd_moves_stock c a ha
    · rw [List.mem_singleton.mp ha]
      exact Tile.Construction.Progress.CaseEntrySf.station_mem_stock lu

/-- Every nonfirst entry uses the preceding shared-label entry as its positive parent. -/
theorem scriptParent_of_shared (script : List (PhysicalMove 3 String))
    (hc : List.IsChain Shared script) (i : Fin script.length) (hi : 0 < i.val) :
    Tile.Construction.Progress.FirstMissing.ScriptParent (simulator code hcode hseed) script i := by
  have hp : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hi
  have hlt : i.val - 1 < i.val := Nat.sub_lt hi Nat.zero_lt_one
  have hslt : i.val - 1 + 1 < script.length := by rw [hp]; exact i.isLt
  obtain ⟨e, he, hb⟩ := shared_link (hcode := hcode) (hseed := hseed)
    (List.isChain_iff_getElem.mp hc (i.val - 1) hslt)
  refine ⟨e, ⟨i.val - 1, lt_trans hlt i.isLt⟩, hlt, ?_, ?_⟩
  · simpa only [List.get_eq_getElem, hp] using he.symm
  · rw [Tile.Construction.Platform.Construction.simulator_temperature]
    simpa only [List.get_eq_getElem, hp] using Nat.succ_le_iff.mpr hb

/-- The first role of the produced binder path is the native SELECT entry. -/
theorem entry_of_plan (c : ReceiverContext code)
    (P : Tile.Construction.Progress.CaseEntrySf.SfPlan (hcode := hcode) (hseed := hseed) c) :
    ∃ lu : SelectStationRole, IsEntryRole hcode hseed c lu := by
  have hc : 0 < P.take.column.val := by
    rw [P.take_column]
    unfold Tile.Construction.Select.Sites.siteBit
    omega
  obtain ⟨lu, rest, hrs, hcol, hslot⟩ :=
    Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_first P.take hc
  have hrole := Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_scriptRole P lu
    (by rw [hrs]; exact List.mem_cons_self)
  exact ⟨lu, hrole.1, hrole.2.1, hrole.2.2.1, hrole.2.2.2, hcol, hslot⟩

/-- The existing M4 pre-entry residual is produced from each actual authenticated claim. -/
theorem preEntryScript_proof : PreEntryScript code hcode hseed := by
  intro st placements run raw ancestry materials child c hclaim hnosel hund
  have hp := claim_plan st placements run raw ancestry materials child c hclaim hnosel hund
  obtain ⟨lu, hlu⟩ := entry_of_plan c (Classical.choice hp)
  exact ⟨lu, hlu, script_stock c lu, fun i hi =>
    scriptParent_of_shared _ (script_chain c lu hlu) i hi⟩

end

end Tile.Construction.Intake.PreEntryScript



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.PreEntryScript in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Progress.CaseClaimNoEntry in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1},
    PreEntryScript code hcode hseed :=
  @Tile.Construction.Intake.PreEntryScript.preEntryScript_proof
end
