-- Prove2me | solution 1 for Tile.Construction.Return.RetRegistration.ret_contact
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:05:11.816802+00:00
-- url     : https://prove2.me/submissions/c5fea745-7c3e-47cc-ae9a-06c896d2f3b7

import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows
import Definitions.hex_b7.hex_98.Def_Tile_Construction_Return_RetRegistration
import Definitions.hex_9e.hex_a6.Def_Tile_Construction_Intake_PreEntryScript
import Theorems.hex_ea.hex_b0.Thm_Tile_Construction_Return_WinnerReturnForced_routeA
import Theorems.hex_b5.hex_bb.Thm_Tile_Construction_Native_CD_nativeCd_eq_repaired
import Definitions.hex_f2.hex_63.Def_Tile_Construction_Select_InteriorLift
import Theorems.hex_c7.hex_96.Thm_Tile_Construction_Return_RetRegistration_star_receiver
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

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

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

-- source: Tile.Checker.FiniteSingletonRouteTranslation
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Translation preserves the local cut certificate, including occupancy tests. -/
theorem LocalStepOK.translate
    {S : System d Label} {index : PortIndex d Label}
    {occupied : Finset (Position d)} {row : SingletonRow d Label}
    (h : LocalStepOK S index occupied row) (v : Position d) :
    LocalStepOK S index (occupied.image (Position.translate v))
      ⟨translateMove v row.current, row.out, translateMove v row.next⟩ := by
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · simpa [translateMove, route_nbr_translate] using congrArg (Position.translate v) h.1
  · simpa [translateMove, Finset.mem_image, (Position.translate_injective v).eq_iff] using h.2.1
  · intro out hout
    rcases h.2.2.2 out hout with hocc | hempty
    · left
      simpa only [translateMove, route_nbr_translate] using
        Finset.mem_image_of_mem (Position.translate v) hocc
    · exact Or.inr hempty

/-- The same finite template proves every translated station, independent of
its suffix length and of any unrelated occupied cells. -/
theorem RouteOK.translate
    {S : System d Label} {index : PortIndex d Label}
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (occupied : Finset (Position d))
    (h : RouteOK S index occupied route) (v : Position d) :
    RouteOK S index (occupied.image (Position.translate v))
      (route.map (translateMove v)) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          obtain ⟨⟨out, hlocal⟩, hrest⟩ := h
          refine ⟨⟨out, hlocal.translate v⟩, ?_⟩
          simpa [Finset.image_insert, translateMove] using
            ih (insert current.1 occupied) hrest

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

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

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem decode_atE (v : Cell) (e : Entry) :
    decodeEntry (atE v e) = translateMove (cellPos v) (decodeEntry e) := by
  show (cellPos (atE v e).cell, inventoryTileAt (atE v e).row) =
    (Position.translate (cellPos v) (cellPos e.cell), inventoryTileAt e.row)
  rw [atE_cell, cellPos_addCell]
  rfl

theorem addCell_injective (v : Cell) : Function.Injective (addCell v) := by
  intro a b h
  simp only [addCell, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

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

theorem startT_cells : startT.map Entry.cell = polyline startCorners := templates_rule.1

/-- The stock rows of the installed RET_START are `startRows`. -/
theorem startT_rows : startT.map Entry.row = startRows := templates_rule.2.1

theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1

theorem acontT_cells : acontT.map Entry.cell = polyline acontCorners := templates_rule.2.2.2.1

theorem astopT_cells : astopT.map Entry.cell = polyline astopCorners :=
  templates_rule.2.2.2.2.1

theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1

theorem bcontT_cells : bcontT.map Entry.cell = polyline bcontCorners :=
  templates_rule.2.2.2.2.2.2.1

theorem bstopT_cells : bstopT.map Entry.cell = polyline bstopCorners :=
  templates_rule.2.2.2.2.2.2.2.1

theorem claimEntry_cell : claimEntry.cell = (49, 39, 0) := templates_rule.2.2.2.2.2.2.2.2.1

theorem cprimeIn_cell : cprimeIn.cell = (-3, -4, 12) := templates_rule.2.2.2.2.2.2.2.2.2.1

/-- RET_START has 92 cells. -/
theorem length_startT : startT.length = 92 := by
  have h : startRows.length = 92 := by decide +kernel
  rw [← h, ← startT_rows, List.length_map]

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem aTail_cells (m : ℕ) :
    ∀ k, (aTail m k).map Entry.cell = famA m (aPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [aTail, List.map_append, atL_cells, aTail_cells m k]; rfl

theorem bTail_cells : ∀ k, (bTail k).map Entry.cell = famB (bPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [bTail, List.map_append, atL_cells, bTail_cells k]; rfl

theorem sepA_sound (m : ℕ) {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepA bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (aAnchor m a) p ≠ addCell (aAnchor m b) q := by
  intro heq
  simp only [addCell, aAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hy' : p.2.1 = q.2.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.1 - q.1 = 32 * (b - a) := by omega
  have hmod : (p.1 - q.1) % 32 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.1 - q.1) / 32 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hy', hz', hmod, hdiv, hbad] at hh

theorem sepB_sound {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepB bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (bAnchor a) p ≠ addCell (bAnchor b) q := by
  intro heq
  simp only [addCell, bAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hx' : p.1 = q.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.2.1 - q.2.1 = 17 * (b - a) := by omega
  have hmod : (p.2.1 - q.2.1) % 17 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.2.1 - q.2.1) / 17 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hx', hz', hmod, hdiv, hbad] at hh

theorem neA {m : ℕ} {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepA bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InA m T1 O1 c) (hd : InA m T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepA_sound m h hx hy (hO a b ha hb)

theorem neB {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepB bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InB T1 O1 c) (hd : InB T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepB_sound h hx hy (hO a b ha hb)

theorem inA_single {m : ℕ} {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (aAnchor m a))) : InA m T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inB_single {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (bAnchor a))) : InB T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inA_fam {m : ℕ} {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famA m T k) :
    InA m T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem inB_fam {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famB T k) :
    InB T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famB T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem nodup_famA (m : ℕ) {T : List Cell} (hT : T.Nodup)
    (hsep : sepA (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famA m T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famA, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famA m hT hsep k, ?_⟩
      intro c hc d hd
      exact neA hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inA_single hc) (inA_fam hd)

theorem nodup_famB {T : List Cell} (hT : T.Nodup)
    (hsep : sepB (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famB T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famB, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famB hT hsep k, ?_⟩
      intro c hc d hd
      exact neB hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_single hc) (inB_fam hd)

theorem hCells_eq : hCells = hCellsR := by
  rw [hCells, hCellsR, List.map_append, startT_cells, ainFork_cells]

theorem aPCells_eq : aPCells = aPCellsR := by
  rw [aPCells, aPCellsR, aPeriod, List.map_append, acontT_cells, ainFork_cells]

theorem astopCells_eq : astopCells = astopCellsR := astopT_cells

theorem binCells_eq : binCells = binCellsR := binFork_cells

theorem bPCells_eq : bPCells = bPCellsR := by
  rw [bPCells, bPCellsR, bPeriod, List.map_append, bcontT_cells, binFork_cells]

theorem bstopCells_eq : bstopCells = bstopCellsR := bstopT_cells

theorem claimCell_eqR : claimCell = claimCellR := claimEntry_cell

theorem cprimeIn_cellR : cprimeIn.cell = cprimeCellR := cprimeIn_cell

theorem chk_nodup :
    hCells.Nodup ∧ aPCells.Nodup ∧ astopCells.Nodup ∧ binCells.Nodup ∧ bPCells.Nodup ∧
      bstopCells.Nodup := by
  have h : hCellsR.Nodup ∧ aPCellsR.Nodup ∧ astopCellsR.Nodup ∧ binCellsR.Nodup ∧
      bPCellsR.Nodup ∧ bstopCellsR.Nodup := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The route-A pair checks (`true`: every offset; otherwise the offsets that
occur). -/
theorem chk_sepA :
    sepA (fun _ => true) [claimCell] [saNext] = true ∧
    sepA (fun _ => true) [claimCell] [caCell] = true ∧
    sepA (fun _ => true) [claimCell] hCells = true ∧
    sepA (fun _ => true) [claimCell] aPCells = true ∧
    sepA (fun _ => true) [claimCell] astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) [saNext] [saNext] = true ∧
    sepA (fun _ => true) [saNext] [caCell] = true ∧
    sepA (fun _ => true) [saNext] hCells = true ∧
    sepA (fun _ => true) [saNext] aPCells = true ∧
    sepA (fun d => decide (d ≤ 0)) [saNext] astopCells = true ∧
    sepA (fun _ => true) [caCell] hCells = true ∧
    sepA (fun d => decide (0 ≤ d)) [caCell] aPCells = true ∧
    sepA (fun _ => true) [caCell] astopCells = true ∧
    sepA (fun d => decide (d < 0)) hCells aPCells = true ∧
    sepA (fun _ => true) hCells astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) aPCells aPCells = true ∧
    sepA (fun _ => true) aPCells astopCells = true := by
  have h : sepA (fun _ => true) [claimCellR] [saNext] = true ∧
      sepA (fun _ => true) [claimCellR] [caCell] = true ∧
      sepA (fun _ => true) [claimCellR] hCellsR = true ∧
      sepA (fun _ => true) [claimCellR] aPCellsR = true ∧
      sepA (fun _ => true) [claimCellR] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) [saNext] [saNext] = true ∧
      sepA (fun _ => true) [saNext] [caCell] = true ∧
      sepA (fun _ => true) [saNext] hCellsR = true ∧
      sepA (fun _ => true) [saNext] aPCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≤ 0)) [saNext] astopCellsR = true ∧
      sepA (fun _ => true) [caCell] hCellsR = true ∧
      sepA (fun d => Decidable.decide (0 ≤ d)) [caCell] aPCellsR = true ∧
      sepA (fun _ => true) [caCell] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d < 0)) hCellsR aPCellsR = true ∧
      sepA (fun _ => true) hCellsR astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) aPCellsR aPCellsR = true ∧
      sepA (fun _ => true) aPCellsR astopCellsR = true := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, claimCell_eqR]
  exact h

/-- The route-B pair checks. -/
theorem chk_sepB :
    sepB (fun d => decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
    sepB (fun _ => true) [sbNext] [cbCell] = true ∧
    sepB (fun _ => true) [sbNext] binCells = true ∧
    sepB (fun _ => true) [sbNext] bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) [sbNext] bstopCells = true ∧
    sepB (fun _ => true) [sbNext] [cprimeIn.cell] = true ∧
    sepB (fun _ => true) [cbCell] binCells = true ∧
    sepB (fun d => decide (0 ≤ d)) [cbCell] bPCells = true ∧
    sepB (fun _ => true) [cbCell] bstopCells = true ∧
    sepB (fun _ => true) [cbCell] [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d < 0)) binCells bPCells = true ∧
    sepB (fun _ => true) binCells bstopCells = true ∧
    sepB (fun _ => true) binCells [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d ≠ 0)) bPCells bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) bPCells bstopCells = true ∧
    sepB (fun _ => true) bPCells [cprimeIn.cell] = true ∧
    sepB (fun _ => true) bstopCells [cprimeIn.cell] = true := by
  have h : sepB (fun d => Decidable.decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
      sepB (fun _ => true) [sbNext] [cbCell] = true ∧
      sepB (fun _ => true) [sbNext] binCellsR = true ∧
      sepB (fun _ => true) [sbNext] bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) [sbNext] bstopCellsR = true ∧
      sepB (fun _ => true) [sbNext] [cprimeCellR] = true ∧
      sepB (fun _ => true) [cbCell] binCellsR = true ∧
      sepB (fun d => Decidable.decide (0 ≤ d)) [cbCell] bPCellsR = true ∧
      sepB (fun _ => true) [cbCell] bstopCellsR = true ∧
      sepB (fun _ => true) [cbCell] [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d < 0)) binCellsR bPCellsR = true ∧
      sepB (fun _ => true) binCellsR bstopCellsR = true ∧
      sepB (fun _ => true) binCellsR [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d ≠ 0)) bPCellsR bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) bPCellsR bstopCellsR = true ∧
      sepB (fun _ => true) bPCellsR [cprimeCellR] = true ∧
      sepB (fun _ => true) bstopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The band checks: every route-A template cell except ASTOP has `y ≥ 8`;
route-B templates stay at `y ≤ 5` (periods: `y ≤ 21`, one pitch lower). -/
theorem chk_band :
    ([claimCell, saNext, caCell] ++ hCells ++ aPCells).all
      (fun c => decide (8 ≤ c.2.1)) = true ∧
    ([sbNext] ++ bPCells).all (fun c => decide (c.2.1 ≤ 21)) = true ∧
    ([cbCell, cprimeIn.cell] ++ binCells ++ bstopCells).all (fun c => decide (c.2.1 ≤ 5)) =
        true := by
  have h : ([claimCellR, saNext, caCell] ++ hCellsR ++ aPCellsR).all
        (fun c => Decidable.decide (8 ≤ c.2.1)) = true ∧
      ([sbNext] ++ bPCellsR).all (fun c => Decidable.decide (c.2.1 ≤ 21)) = true ∧
      ([cbCell, cprimeCellR] ++ binCellsR ++ bstopCellsR).all
        (fun c => Decidable.decide (c.2.1 ≤ 5)) = true := by
    decide +kernel
  rw [cprimeIn_cellR, hCells_eq, aPCells_eq, binCells_eq, bPCells_eq, bstopCells_eq,
    claimCell_eqR]
  exact h

/-- ASTOP (at `a_0 = b_m`) against every route-B template: only the B periods at
the lower anchors `b_g`, `g < m`, can share a column with it, and they do not. -/
theorem chk_sepAstop :
    sepB (fun _ => true) astopCells [sbNext] = true ∧
    sepB (fun _ => true) astopCells [cbCell] = true ∧
    sepB (fun _ => true) astopCells binCells = true ∧
    sepB (fun d => decide (d < 0)) astopCells bPCells = true ∧
    sepB (fun _ => true) astopCells bstopCells = true ∧
    sepB (fun _ => true) astopCells [cprimeIn.cell] = true := by
  have h : sepB (fun _ => true) astopCellsR [sbNext] = true ∧
      sepB (fun _ => true) astopCellsR [cbCell] = true ∧
      sepB (fun _ => true) astopCellsR binCellsR = true ∧
      sepB (fun d => Decidable.decide (d < 0)) astopCellsR bPCellsR = true ∧
      sepB (fun _ => true) astopCellsR bstopCellsR = true ∧
      sepB (fun _ => true) astopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

theorem walk_cells (n m : ℕ) :
    (walk n m ++ [cprimeIn]).map Entry.cell = cellsWA n m ++ cellsWB m := by
  have hb : addCell (bAnchor (m : ℤ)) = addCell (aAnchor m 0) := by rw [bAnchor_eq_aAnchor]
  simp only [walk, cellsWA, cellsWB, List.map_append, atL_cells, aTail_cells, bTail_cells,
    List.map_cons, List.map_nil, hCells, aPCells, astopCells, binCells,
    bPCells, bstopCells, List.append_assoc]
  rw [hb]

theorem mem_cellsWA {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m) :
    InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m astopCells (· = 0) c := by
  simp only [cellsWA, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (inA_single h)
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr (inA_single h))

theorem mem_blockersA {n m : ℕ} {c : Cell} (h : c ∈ blockersA n m) :
    InA m [claimCell] (· = n) c ∨ InA m [saNext] (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m [caCell] (· = 0) c := by
  simp only [blockersA, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact Or.inl ⟨(n : ℤ), rfl, claimCell, List.mem_singleton_self _, h⟩
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩)

theorem inB_zero {T : List Cell} {c : Cell} (h : c ∈ T) : InB T (· = 0) c :=
  ⟨0, rfl, c, h, by simp [addCell, bAnchor]⟩

theorem mem_cellsWB {m : ℕ} {c : Cell} (h : c ∈ cellsWB m) :
    InB binCells (· = m) c ∨ InB bPCells (fun a => 0 ≤ a ∧ a < m) c ∨
      InB bstopCells (· = 0) c ∨ InB [cprimeIn.cell] (· = 0) c := by
  simp only [cellsWB, List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (inB_single h)
  · exact Or.inr (Or.inl (inB_fam h))
  · exact Or.inr (Or.inr (Or.inl (inB_zero h)))
  · exact Or.inr (Or.inr (Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))))

theorem mem_blockersB {m : ℕ} {c : Cell} (h : c ∈ blockersB m) :
    InB [sbNext] (fun a => 0 ≤ a ∧ a < m) c ∨ InB [cbCell] (· = 0) c := by
  simp only [blockersB, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact Or.inl (inB_fam h)
  · exact Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))

theorem bandA {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell}
    (hT : ∀ x ∈ T, 8 ≤ x.2.1) (hc : InA m T O c) : 17 * (m : ℤ) + 8 ≤ c.2.1 := by
  obtain ⟨a, -, x, hx, rfl⟩ := hc
  have := hT x hx
  simp only [addCell, aAnchor]
  omega

theorem bandB {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell} (Y : ℤ)
    (hT : ∀ x ∈ T, x.2.1 ≤ Y) (hO : ∀ a, O a → 17 * a + Y ≤ 17 * (m : ℤ) + 5)
    (hc : InB T O c) : c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  have h1 := hT x hx
  have h2 := hO a ha
  simp only [addCell, bAnchor]
  omega

theorem band_all {L : List Cell} {P : Cell → Prop} [DecidablePred P]
    (h : L.all (fun c => decide (P c)) = true) : ∀ x ∈ L, P x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- Every route-A cell (walk or blocker) other than an ASTOP cell lies at
`y ≥ 17 m + 8`. -/
theorem band_groupA {n m : ℕ} {c : Cell}
    (h : c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) :
    17 * (m : ℤ) + 8 ≤ c.2.1 := by
  have hb := band_all chk_band.1
  rcases h with h | h | h
  · rcases mem_blockersA h with h | h | h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h

/-- Every route-B cell (walk, C' entry or blocker) lies at `y ≤ 17 m + 5`. -/
theorem band_groupB {m : ℕ} {c : Cell} (h : c ∈ blockersB m ∨ c ∈ cellsWB m) :
    c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  have h21 := band_all chk_band.2.1
  have h5 := band_all chk_band.2.2
  rcases h with h | h
  · rcases mem_blockersB h with h | h
    · exact bandB 21 (fun x hx => h21 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
  · rcases mem_cellsWB h with h | h | h | h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 21 (fun x hx => h21 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx])) (fun a ha => by omega) h

/-- ASTOP, at the anchor `a_0 = b_m`, avoids every route-B cell (`chk_sepAstop`). -/
theorem astop_ne {m : ℕ} {c d : Cell} (hc : InA m astopCells (· = 0) c)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chk_sepAstop
  have hc' : InB astopCells (· = (m : ℤ)) c := by
    obtain ⟨a, rfl, x, hx, rfl⟩ := hc
    exact ⟨m, rfl, x, hx, by rw [bAnchor_eq_aAnchor]⟩
  rcases hd with hd | hd
  · rcases mem_blockersB hd with hd | hd
    · exact neB h1 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h2 (fun _ _ _ _ => rfl) hc' hd
  · rcases mem_cellsWB hd with hd | hd | hd | hd
    · exact neB h3 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h4 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc' hd
    · exact neB h5 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h6 (fun _ _ _ _ => rfl) hc' hd

theorem cross_ne {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m ∨ c ∈ cellsWA n m)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  have hc' : (c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨
      InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) ∨ InA m astopCells (· = 0) c := by
    rcases hc with hc | hc
    · exact Or.inl (Or.inl hc)
    · rcases mem_cellsWA hc with h | h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  rcases hc' with hc' | hc'
  · intro heq
    have h1 := band_groupA hc'
    have h2 := band_groupB hd
    rw [heq] at h1
    omega
  · exact astop_ne hc' hd

theorem sepAA {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m) (hd : d ∈ cellsWA n m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepA
  rcases mem_blockersA hc with hc | hc | hc <;> rcases mem_cellsWA hd with hd | hd | hd
  · exact neA h3 (fun _ _ _ _ => rfl) hc hd
  · exact neA h4 (fun _ _ _ _ => rfl) hc hd
  · exact neA h5 (fun _ _ _ _ => rfl) hc hd
  · exact neA h8 (fun _ _ _ _ => rfl) hc hd
  · exact neA h9 (fun _ _ _ _ => rfl) hc hd
  · exact neA h10 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h11 (fun _ _ _ _ => rfl) hc hd
  · exact neA h12 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h13 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersA (n m : ℕ) : (blockersA n m).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := chk_sepA
  rw [blockersA, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ⟨nodup_famA m (List.nodup_singleton _) h6 n, List.nodup_singleton _, ?_⟩⟩
  · intro hmem
    rw [List.mem_append] at hmem
    have hc : InA m [claimCell] (· = n) (addCell (aAnchor m n) claimEntry.cell) :=
      ⟨n, rfl, claimCell, List.mem_singleton_self _, rfl⟩
    rcases hmem with h | h
    · exact neA h1 (fun _ _ _ _ => rfl) hc (inA_fam h) rfl
    · rw [List.mem_singleton] at h
      exact neA h2 (fun _ _ _ _ => rfl) hc ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩ rfl
  · intro c hc d hd
    rw [List.mem_singleton] at hd
    exact neA h7 (fun _ _ _ _ => rfl) (inA_fam hc) ⟨0, rfl, caCell, List.mem_singleton_self _, hd⟩

theorem nodup_cellsWA (n m : ℕ) : (cellsWA n m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14, h15, h16, h17⟩ := chk_sepA
  obtain ⟨nH, nP, nS, -⟩ := chk_nodup
  rw [cellsWA, List.nodup_append, List.nodup_append]
  refine ⟨⟨nH.map (addCell_injective _), nodup_famA m nP h16 n, ?_⟩,
    nS.map (addCell_injective _), ?_⟩
  · intro c hc d hd
    exact neA h14 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inA_single hc) (inA_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neA h15 (fun _ _ _ _ => rfl) (inA_single hc) (inA_single hd)
    · exact neA h17 (fun _ _ _ _ => rfl) (inA_fam hc) (inA_single hd)

theorem sepBB {m : ℕ} {c d : Cell} (hc : c ∈ blockersB m) (hd : d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := chk_sepB
  rcases mem_blockersB hc with hc | hc <;> rcases mem_cellsWB hd with hd | hd | hd | hd
  · exact neB h3 (fun _ _ _ _ => rfl) hc hd
  · exact neB h4 (fun _ _ _ _ => rfl) hc hd
  · exact neB h5 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h6 (fun _ _ _ _ => rfl) hc hd
  · exact neB h7 (fun _ _ _ _ => rfl) hc hd
  · exact neB h8 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h9 (fun _ _ _ _ => rfl) hc hd
  · exact neB h10 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersB (m : ℕ) : (blockersB m).Nodup := by
  obtain ⟨h1, h2, -⟩ := chk_sepB
  rw [blockersB, List.nodup_append]
  refine ⟨nodup_famB (List.nodup_singleton _) h1 m, List.nodup_singleton _, ?_⟩
  intro c hc d hd
  rw [List.mem_singleton] at hd
  exact neB h2 (fun _ _ _ _ => rfl) (inB_fam hc)
    (inB_zero (by rw [hd]; exact List.mem_singleton_self _))

theorem nodup_cellsWB (m : ℕ) : (cellsWB m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepB
  obtain ⟨-, -, -, nB, nP, nS⟩ := chk_nodup
  rw [cellsWB, List.nodup_append, List.nodup_append, List.nodup_append]
  have hX : ∀ {c}, c ∈ [cprimeIn.cell] → InB [cprimeIn.cell] (· = 0) c := fun h => inB_zero h
  refine ⟨⟨⟨nB.map (addCell_injective _), nodup_famB nP h14 m, ?_⟩, nS, ?_⟩,
    List.nodup_singleton _, ?_⟩
  · intro c hc d hd
    exact neB h11 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inB_single hc) (inB_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neB h12 (fun _ _ _ _ => rfl) (inB_single hc) (inB_zero hd)
    · exact neB h15 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_fam hc) (inB_zero hd)
  · intro c hc d hd
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact neB h13 (fun _ _ _ _ => rfl) (inB_single hc) (hX hd)
    · exact neB h16 (fun _ _ _ _ => rfl) (inB_fam hc) (hX hd)
    · exact neB h17 (fun _ _ _ _ => rfl) (inB_zero hc) (hX hd)

/-- **The blockers and the cells of the walk (with the C' entry) are pairwise
distinct.** -/
theorem nodup_all (n m : ℕ) :
    (blockers n m ++ (walk n m ++ [cprimeIn]).map Entry.cell).Nodup := by
  rw [walk_cells, blockers, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_blockersA n m, nodup_blockersB m, ?_⟩,
    ⟨nodup_cellsWA n m, nodup_cellsWB m, ?_⟩, ?_⟩
  · intro c hc d hd
    exact cross_ne (Or.inl hc) (Or.inl hd)
  · intro c hc d hd
    exact cross_ne (Or.inr hc) (Or.inr hd)
  · intro c hc d hd
    rw [List.mem_append] at hc hd
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact sepAA hc hd
    · exact cross_ne (Or.inl hc) (Or.inr hd)
    · exact (cross_ne (Or.inr hd) (Or.inl hc)).symm
    · exact sepBB hc hd

/-- **Weakening of a route certificate.**  A certificate from the occupied set
`occ` stays valid from a larger set `occ'` as long as no later route cell is in
`occ'` without being in `occ`. -/
theorem routeOK_mono (S : System 3 Label) :
    ∀ (r : List (Position 3 × PhysicalTile)) (occ occ' : Finset (Position 3)),
      RouteOK S portIndex occ r → occ ⊆ occ' → (∀ x ∈ r.tail, x.1 ∈ occ' → x.1 ∈ occ) →
      RouteOK S portIndex occ' r
  | [], _, _, _, _, _ => trivial
  | [_], _, _, _, _, _ => trivial
  | cur :: nxt :: rest, occ, occ', h, hsub, hfresh => by
      obtain ⟨⟨out, h1, h2, h3, h4⟩, hr⟩ := h
      refine ⟨⟨out, h1, fun hm => h2 (hfresh nxt (by simp) hm), h3,
        fun d hd => (h4 d hd).imp_left (fun h => hsub h)⟩,
        routeOK_mono S (nxt :: rest) (insert cur.1 occ) (insert cur.1 occ') hr
          (Finset.insert_subset_insert _ hsub) ?_⟩
      intro x hx hmem
      rw [Finset.mem_insert] at hmem ⊢
      rcases hmem with h | h
      · exact Or.inl h
      · exact Or.inr (hfresh x (List.mem_cons_of_mem _ hx) h)

/-- **Gluing two route certificates** at the handoff move `h`: the first piece
is checked up to `h`, the rest from `h` with the first piece's cells occupied. -/
theorem routeOK_append (S : System 3 Label) :
    ∀ (p : List (Position 3 × PhysicalTile)) (h : Position 3 × PhysicalTile)
      (rest : List (Position 3 × PhysicalTile)) (occ : Finset (Position 3)),
      RouteOK S portIndex occ (p ++ [h]) → RouteOK S portIndex (occ ∪ cellsOf p) (h :: rest) →
      RouteOK S portIndex occ (p ++ h :: rest)
  | [], h, rest, occ, _, h2 => by
      have e : occ ∪ cellsOf [] = occ := by simp [cellsOf]
      rw [e] at h2
      exact h2
  | [a], h, rest, occ, h1, h2 => by
      have h1' : RouteOK S portIndex occ [a, h] := h1
      obtain ⟨hs, -⟩ := h1'
      show RouteOK S portIndex occ (a :: h :: rest)
      refine ⟨hs, ?_⟩
      have e : occ ∪ cellsOf [a] = insert a.1 occ := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        tauto
      rw [e] at h2
      exact h2
  | a :: b :: p, h, rest, occ, h1, h2 => by
      have h1' : RouteOK S portIndex occ (a :: b :: (p ++ [h])) := h1
      obtain ⟨hs, hr⟩ := h1'
      show RouteOK S portIndex occ (a :: b :: (p ++ h :: rest))
      refine ⟨hs, ?_⟩
      have e : insert a.1 occ ∪ cellsOf (b :: p) = occ ∪ cellsOf (a :: b :: p) := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.mem_cons]
        tauto
      have := routeOK_append S (b :: p) h rest (insert a.1 occ) hr (by rw [e]; exact h2)
      exact this

theorem Fresh.next {occ : Finset (Position 3)} {p : List (Position 3 × PhysicalTile)}
    {h : Position 3 × PhysicalTile} {rest : List (Position 3 × PhysicalTile)}
    (hF : Fresh occ (p ++ h :: rest)) : Fresh (occ ∪ cellsOf p) (h :: rest) := by
  obtain ⟨hnd, hocc⟩ := hF
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨hnd.2.1, fun x hx hm => ?_⟩
  rw [Finset.mem_union] at hm
  rcases hm with hm | hm
  · exact hocc x (List.mem_append_right _ hx) hm
  · rw [cellsOf, List.mem_toFinset] at hm
    exact hnd.2.2 _ hm _ (List.mem_map_of_mem hx) rfl

/-- One step of the descent: a locally checked piece `p` handing off to `h`,
followed by a certified rest. -/
theorem route_step (S : System 3 Label) {occ loc : Finset (Position 3)}
    {p : List (Position 3 × PhysicalTile)} {h : Position 3 × PhysicalTile}
    {rest : List (Position 3 × PhysicalTile)}
    (hF : Fresh occ (p ++ h :: rest)) (hloc : RouteOK S portIndex loc (p ++ [h]))
    (hsub : loc ⊆ occ) (hnext : RouteOK S portIndex (occ ∪ cellsOf p) (h :: rest)) :
    RouteOK S portIndex occ (p ++ h :: rest) := by
  refine routeOK_append S p h rest occ (routeOK_mono S _ loc occ hloc hsub ?_) hnext
  intro x hx hm
  have hx' : x ∈ p ++ h :: rest := by
    have := List.mem_of_mem_tail hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at this ⊢
    tauto
  exact absurd hm (hF.2 x hx')

theorem mv_append (a b : List Entry) : mv (a ++ b) = mv a ++ mv b := List.map_append

theorem mv_atL_snoc (v : Cell) (L : List Entry) (e : Entry) :
    mv (atL v (L ++ [e])) = mv (atL v L) ++ [decodeEntry (atE v e)] := by
  simp [mv, atL]

/-- **A kernel-checked template, translated to an anchor**, is a route
certificate from its translated blockers. -/
theorem local_at (S : System 3 Label) (hphysics : S.glue = physics) (v : Cell)
    (blk : List Cell) (L : List Entry) (h : rawRouteCheck blk L = true) :
    RouteOK S portIndex ((blk.map fun c => cellPos (addCell v c)).toFinset) (mv (atL v L)) := by
  have h1 := RouteOK.translate _ _ (rawRouteCheck_sound S hphysics L blk h) (cellPos v)
  have e1 : ((blk.map cellPos).toFinset).image (Position.translate (cellPos v)) =
      (blk.map fun c => cellPos (addCell v c)).toFinset := by
    ext p
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, cellPos_addCell v c⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, (cellPos_addCell v c).symm⟩
  have e2 : (L.map decodeEntry).map (translateMove (cellPos v)) = mv (atL v L) := by
    simp [mv, atL, List.map_map, Function.comp_def, decode_atE]
  rw [e1, e2] at h1
  exact h1

theorem mem_cellsOf_atL {v : Cell} {L : List Entry} {c : Cell} (hc : c ∈ L.map Entry.cell) :
    cellPos (addCell v c) ∈ cellsOf (mv (atL v L)) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  rw [cellsOf, List.mem_toFinset]
  show _ ∈ ((L.map (atE v)).map decodeEntry).map Prod.fst
  exact List.mem_map.mpr ⟨decodeEntry (atE v e),
    List.mem_map.mpr ⟨atE v e, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩

theorem chk_start (final : Bool) :
    rawRouteCheck [claimCell, aReader final] (startT ++ ainFork ++ [aExit final]) = true := by
  cases final <;> decide +kernel

theorem eq_cons_of_head {L : List Entry} {a : Entry} (h : L.head? = some a) :
    L = a :: L.tail := by
  cases L with
  | nil => simp at h
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [h, List.tail_cons]

theorem chk_heads :
    acontT = atE (32, 0, 0) aContExit :: acontT.tail ∧
    astopT = aStopExit :: astopT.tail ∧
    bcontT = atE (0, 17, 0) bContExit :: bcontT.tail ∧
    bstopT = bStopExit :: bstopT.tail ∧
    forkA ∈ ainFork.map Entry.cell ∧ forkB ∈ binFork.map Entry.cell := by
  have hf : forkA ∈ polyline ainCorners ∧ forkB ∈ polyline binCorners := by
    decide +kernel
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ := templates_rule
  rw [ainFork_cells, binFork_cells]
  exact ⟨eq_cons_of_head h1, eq_cons_of_head h2, eq_cons_of_head h3, eq_cons_of_head h4,
    hf.1, hf.2⟩

theorem atE_atE (u v : Cell) (e : Entry) : atE u (atE v e) = atE (addCell u v) e := by
  simp only [atE, addCell, add_assoc]

theorem aAnchor_step (m i : ℕ) : addCell (aAnchor m i) (32, 0, 0) =
    aAnchor m ((i + 1 : ℕ) : ℤ) := by
  ext <;> simp [addCell, aAnchor, Nat.cast_add, Nat.cast_one]; ring

theorem sa_succ (m j : ℕ) :
    addCell (aAnchor m ((j + 1 : ℕ) : ℤ)) saCell = addCell (aAnchor m j) saNext := by
  ext <;> simp [addCell, aAnchor, saCell, saNext, Nat.cast_add, Nat.cast_one]; ring

theorem sb_succ (j : ℕ) :
    addCell (bAnchor ((j + 1 : ℕ) : ℤ)) sbCell = addCell (bAnchor j) sbNext := by
  ext <;> simp [addCell, bAnchor, sbCell, sbNext, Nat.cast_add, Nat.cast_one]; ring

theorem RA_zero (m : ℕ) : RA m 0 = RM m := by simp [RA, aTail, mv]

theorem RA_succ (m i : ℕ) : RA m (i + 1) = mv (atL (aAnchor m i) aPeriod) ++ RA m i := by
  simp [RA, aTail, mv_append, List.append_assoc]

theorem RM_head (m : ℕ) :
    ∃ rest, RM m = decodeEntry (atE (aAnchor m 0) (aExit true)) :: rest := by
  refine ⟨mv (atL (bAnchor m) (astopT.tail ++ binFork)) ++ RB m, ?_⟩
  rw [RM, aExit, if_pos rfl, ← bAnchor_eq_aAnchor]
  conv_lhs => rw [chk_heads.2.1]
  simp [mv, atL]

theorem RA_head_succ (m i : ℕ) :
    ∃ rest, RA m (i + 1) = decodeEntry (atE (aAnchor m ((i + 1 : ℕ) : ℤ)) (aExit false)) ::
        rest := by
  refine ⟨mv (atL (aAnchor m i) acontT.tail) ++ mv (atL (aAnchor m i) ainFork) ++ RA m i, ?_⟩
  rw [RA_succ, aPeriod, aExit, if_neg Bool.false_ne_true, ← aAnchor_step, ← atE_atE]
  conv_lhs => rw [chk_heads.1]
  simp [mv, atL, List.append_assoc]

theorem RA_head (m : ℕ) : ∀ i : ℕ,
    ∃ rest, RA m i = decodeEntry (atE (aAnchor m i) (aExit (decide (i = 0)))) :: rest
  | 0 => by
      obtain ⟨rest, h⟩ := RM_head m
      exact ⟨rest, by rw [RA_zero, h]; rfl⟩
  | i + 1 => by
      obtain ⟨rest, h⟩ := RA_head_succ m i
      exact ⟨rest, by rw [h]; rfl⟩

theorem subset_pair {v : Cell} {c₁ c₂ : Cell} {occ : Finset (Position 3)}
    (h₁ : cellPos (addCell v c₁) ∈ occ) (h₂ : cellPos (addCell v c₂) ∈ occ) :
    ([c₁, c₂].map fun c => cellPos (addCell v c)).toFinset ⊆ occ := by
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h₁
  · exact h₂

theorem mem_blockerSet {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) :
    cellPos c ∈ blockerSet n m :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem blk_claim (n m : ℕ) : addCell (aAnchor m n) claimCell ∈ blockers n m :=
  List.mem_append_left _ List.mem_cons_self

theorem blk_ca (n m : ℕ) : addCell (aAnchor m 0) caCell ∈ blockers n m :=
  List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_singleton_self _)))

theorem blk_sa (n m j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    addCell (aAnchor m j) saCell ∈ blockers n m := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [sa_succ]
  refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
  exact (mem_famA m [saNext] _ n).mpr ⟨j', by omega, saNext, List.mem_singleton_self _, rfl⟩

theorem blk_cb (n m : ℕ) : cbCell ∈ blockers n m :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem blk_sb (n m j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ m) :
    addCell (bAnchor j) sbCell ∈ blockers n m := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [sb_succ]
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  exact (mem_famB [sbNext] _ m).mpr ⟨j', by omega, sbNext, List.mem_singleton_self _, rfl⟩

theorem walk_split (n m : ℕ) :
    mv (walk n m) ++ [decodeEntry cprimeIn] = mv (atL (aAnchor m n) (startT ++ ainFork)) ++
        RA m n := by
  simp [walk, RA, RM, RB, mv_append, List.append_assoc]

theorem map_fst_mv (L : List Entry) : (mv L).map Prod.fst = (L.map Entry.cell).map cellPos := by
  simp [mv, decodeEntry, List.map_map, Function.comp_def]

/-- The walk with its C' entry is fresh for the blocker set. -/
theorem walk_fresh (n m : ℕ) :
    Fresh (blockerSet n m) (mv (walk n m) ++ [decodeEntry cprimeIn]) := by
  have hall := nodup_all n m
  rw [List.nodup_append] at hall
  obtain ⟨-, hw, hsep⟩ := hall
  have e : mv (walk n m) ++ [decodeEntry cprimeIn] = mv (walk n m ++ [cprimeIn]) := by
    simp [mv]
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [map_fst_mv]
    exact hw.map cellPos_injective
  · intro x hx hmem
    unfold mv at hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    rw [blockerSet, List.mem_toFinset] at hmem
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
    exact hsep c hc e'.cell (List.mem_map_of_mem he') (cellPos_injective hce)

/-- **The whole-stock route certificate of the winner return.** -/
theorem walk_routeOK (S : System 3 Label) (hphysics : S.glue = physics) (n m : ℕ) :
    RouteOK S portIndex (blockerSet n m) (mv (walk n m) ++ [decodeEntry cprimeIn]) := by
  have hF := walk_fresh n m
  obtain ⟨rest, hhead⟩ := RA_head m n
  have hloc := local_at S hphysics (aAnchor m n) _ _ (chk_start (decide (n = 0)))
  rw [mv_atL_snoc] at hloc
  rw [walk_split, hhead] at hF ⊢
  refine route_step S hF hloc (subset_pair (mem_blockerSet (blk_claim n m)) ?_) ?_
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simpa [aReader] using mem_blockerSet (blk_ca 0 m)
    · have hne : decide (n = 0) = false := by simp; omega
      rw [hne, aReader, if_neg Bool.false_ne_true]
      exact mem_blockerSet (blk_sa n m n hpos le_rfl)
  · rw [← hhead]
    refine routeA S hphysics m n _ (by rw [hhead]; exact hF.next) ?_ ?_ ?_ ?_ ?_
    · exact Finset.mem_union_right _ (mem_cellsOf_atL (by
        rw [List.map_append]; exact List.mem_append_right _ chk_heads.2.2.2.2.1))
    · intro j h1 h2
      exact Finset.mem_union_left _ (mem_blockerSet (blk_sa n m j h1 (by omega)))
    · exact Finset.mem_union_left _ (mem_blockerSet (blk_ca n m))
    · intro j h1 h2
      exact Finset.mem_union_left _ (mem_blockerSet (blk_sb n m j h1 h2))
    · exact Finset.mem_union_left _ (mem_blockerSet (blk_cb n m))

end Tile.Construction.Return.WinnerReturnForced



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

end Tile.Construction.Labels.CDprime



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

theorem refRet_glue : refRet.glue = physics := rfl

theorem row_atL {v : Cell} {L : List Entry} {en : Entry} (h : en ∈ atL v L) :
    ∃ e0 ∈ L, en.row = e0.row := by
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp h
  exact ⟨e0, he0, rfl⟩

theorem row_aTail (m : ℕ) : ∀ k, ∀ en ∈ aTail m k, ∃ e0 ∈ aPeriod, en.row = e0.row
  | 0, en, h => by simp [aTail] at h
  | k + 1, en, h => by
      rw [aTail, List.mem_append] at h
      rcases h with h | h
      · exact row_atL h
      · exact row_aTail m k en h

theorem row_bTail : ∀ k, ∀ en ∈ bTail k, ∃ e0 ∈ bPeriod, en.row = e0.row
  | 0, en, h => by simp [bTail] at h
  | k + 1, en, h => by
      rw [bTail, List.mem_append] at h
      rcases h with h | h
      · exact row_atL h
      · exact row_bTail k en h

/-- **Every walk entry's stock row is a template row.** -/
theorem walk_row (n m : ℕ) (en : Entry) (h : en ∈ walk n m) : en.row ∈ retRows := by
  have key : ∃ e0, (e0 ∈ startT ∨ e0 ∈ ainFork ∨ e0 ∈ aPeriod ∨ e0 ∈ astopT ∨ e0 ∈ binFork ∨
      e0 ∈ bPeriod ∨ e0 ∈ bstopT) ∧ en.row = e0.row := by
    simp only [walk, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h
    · obtain ⟨e0, he0, hr⟩ := row_atL h
      rcases List.mem_append.mp he0 with h0 | h0
      · exact ⟨e0, Or.inl h0, hr⟩
      · exact ⟨e0, Or.inr (Or.inl h0), hr⟩
    · obtain ⟨e0, he0, hr⟩ := row_aTail m n en h
      exact ⟨e0, Or.inr (Or.inr (Or.inl he0)), hr⟩
    · obtain ⟨e0, he0, hr⟩ := row_atL h
      rcases List.mem_append.mp he0 with h0 | h0
      · exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inl h0))), hr⟩
      · exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0)))), hr⟩
    · obtain ⟨e0, he0, hr⟩ := row_bTail m en h
      exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he0))))), hr⟩
    · exact ⟨en, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))), rfl⟩
  obtain ⟨e0, h0, hr⟩ := key
  rw [hr, retRows, List.mem_map]
  refine ⟨e0, ?_, rfl⟩
  simp only [List.mem_append]
  tauto

/-- The certificate of the walk in the reference system. -/
theorem retRoute_ok (n m : ℕ) : RouteOK refRet portIndex (blockerSet n m) (retRoute n m) :=
  walk_routeOK refRet rfl n m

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

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P GoodStep GoodRoute walk blk)

theorem headPiece_cons : headPiece = ((-3, -4, -2), .role (.c 0)) :: headPiece.tail := rfl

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

theorem cdOff_first (k : ℕ) :
    Position.translate (cdOff k) (P (((-3, -4, -2) : Pt) + sh k)) =
      Tile.Construction.Return.Generated.cellPos cprimeIn.cell := by
  funext i
  fin_cases i <;> simp [Position.translate, cdOff, P, sh, cprimeIn,
    Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
    Tile.Construction.Return.Generated.Entry.cell]

end Native

end

end Tile.Construction.Return.CdNativeJ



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

theorem theta_surjective (j s : Fin 4) (e : Direction 3) :
    theta j s ((Race55Source.rot s).symm ((Race55Source.rot j).symm e)) = e := by
  unfold theta
  simp only [Equiv.apply_symm_apply]

end Tile.Construction.Race.Labels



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

open Tile.Construction.Return.CdNativeJ (RT tileOf konnTile gateTile refSys refStock)

open Tile.Construction.Return.CdCoherence (portName spellCD spellCD_face)

open Tile.Construction.Family.AlphabetPresenter (ZStem)

noncomputable section

theorem fCS'_off (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String)
    (t : PhysicalTile 3 Port) (h : t ≠ konnTile) :
    fCS' s g t = Tile.Construction.Family.GateFibre3.fCS s g t := by
  classical
  simp only [fCS', if_neg h]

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

theorem fN_role (frame s : Fin 4) (r : Role) :
    fN frame s (inventoryTileAt (roleRow r).val) =
      spellCD frame s (sourceFaces r) := by
  rw [fN_eq_spellWire_of_source frame s (row_source_role r)]
  exact spellWire_cd frame s (sourceFaces r)

theorem fN_cprime (frame s : Fin 4) :
    fN frame s (inventoryTileAt cprimeIn.row) =
      spellCD frame s (sourceFaces (.c 0)) :=
  fN_role frame s (.c 0)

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

theorem fCS'_role (hstart : StartShape) (s : Fin 4) (r : Role) :
    fCS' s (spellCD 2 s) (sourceFaces r) = spellCD 2 s (sourceFaces r) := by
  classical
  rw [fCS'_off s (spellCD 2 s) _ (role_ne_konn r)]
  unfold Tile.Construction.Family.GateFibre3.fCS
  by_cases h0 : sourceFaces r = sourceFaces (.c 0)
  · rw [if_pos h0, fS_cprime_eq_fN hstart, fN_cprime, ← h0]
  · rw [if_neg h0, if_neg (role_ne_gate r)]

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

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily sIn sOut sInLabel sOutLabel)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Race.Labels

open Tile.Construction.Race.Spell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem rotD_eq_theta : ∀ (j s : Fin 4) (e : Direction 3), rotD j s e = theta j s e := by
  decide

attribute [local irreducible] Tile.Construction.Return.Generated.inventoryTileAt startRow

end Tile.Construction.Race.RetFibre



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

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

open Tile.Construction.Race.Labels

open Tile.Construction.Race.Spell

open Tile.Construction.Race.RetFibre

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem rotD_surjective (j s : Fin 4) (e : Direction 3) : ∃ d, rotD j s d = e :=
  ⟨_, by rw [rotD_eq_theta]; exact theta_surjective j s e⟩

end Tile.Construction.Return.RetContact



end

-- source: Tile.Construction.Intake.PreEntryScript
section

set_option autoImplicit false

namespace Tile.Construction.Intake.PreEntryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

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

theorem ret_moves_exit_eq (c : ReceiverContext code) :
    c.retMoves hcode hseed ++ [retExit (hcode := hcode) (hseed := hseed) c] =
      (Tile.Construction.Return.RetNativeJ.retRoute c.retWidth c.height).map fun a =>
        ((c.retFrame hcode hseed).ρ a.1, Tile.Construction.Return.RetResidue.fS 2 c.side a.2) := by
  simp only [ReceiverContext.retMoves, Tile.Construction.Return.RetNativeJ.schedR,
      Tile.Construction.Return.RetNativeJ.retRoute,
    List.map_append, List.map_cons, List.map_nil]
  rfl

/-- RET leaves C′ unplaced, and CD owns that exact same full-tile boundary entry. -/
theorem ret_exit_eq_cd_first (c : ReceiverContext code) :
    retExit (hcode := hcode) (hseed := hseed) c =
      cdFirst (hcode := hcode) (hseed := hseed) c := by
  apply Prod.ext
  · change (c.retFrame hcode hseed).ρ
        (Tile.Construction.Return.Generated.cellPos
            Tile.Construction.Return.Generated.cprimeIn.cell) =
      (c.retFrame hcode hseed).ρ (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
          c.cdWidth)
        (Tile.Construction.Passes.Out.BtermLiftJ.P (((-3, -4, -2) :
            Tile.Construction.Passes.Out.BtermLiftJ.Pt) + Tile.Construction.Return.CdNativeJ.sh
            c.cdWidth)))
    rw [Tile.Construction.Return.CdNativeJ.cdOff_first]
  · dsimp only [retExit, cdFirst, Tile.Construction.Return.CdNativeJ.mapM,
      Tile.Construction.Return.CdNativeJ.toMove]
    rw [show Tile.Construction.Return.CdNativeJ.tileOf (.role (.c 0)) =
        Tile.Construction.Labels.CDprime.sourceFaces (.c 0) from rfl,
      Tile.Construction.Native.CD.nativeCd_eq_repaired,
      Tile.Construction.Return.CdInstalledRepair.fCS'_role
          Tile.Construction.Native.CD.start_shape92,
      Tile.Construction.Return.CdInstalledRepair.fS_cprime_eq_fN
          Tile.Construction.Native.CD.start_shape92,
      Tile.Construction.Return.CdInstalledRepair.fN_cprime]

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

theorem cd_moves_cons (c : ReceiverContext code) :
    ∃ rest, c.cdMoves hcode hseed = cdFirst (hcode := hcode) (hseed := hseed) c :: rest := by
  rw [cd_moves_eq]
  unfold Tile.Construction.Return.CdNativeJ.routeM
  rw [Tile.Construction.Return.CdNativeJ.headPiece_cons]
  exact ⟨_, rfl⟩

end

end Tile.Construction.Intake.PreEntryScript



end

-- source: Tile.Construction.Return.RetRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Return.Generated (Label inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

open Tile.Construction.Race.Labels (theta raceTile OutHead)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Consecutive moves of a checked route are local steps, and the step's occupied set is the
route's initial occupied set together with the cells of the earlier route moves. -/
theorem routeOK_step_occ {La : Type} [DecidableEq La] {S : System 3 La} {idx : PortIndex 3 La} :
    ∀ (l : List (Position 3 × PhysicalTile 3 La))
      (occ : Finset (Position 3)) (n : ℕ) (hn : n + 1 < l.length),
      RouteOK S idx occ l →
        ∃ occ' out, LocalStepOK S idx occ' ⟨l[n], out, l[n + 1]⟩ ∧
          ∀ p ∈ occ', p ∈ occ ∨ p ∈ (l.take n).map Prod.fst
  | [], _, n, hn, _ => absurd hn (by simp)
  | [_], _, n, hn, _ => absurd hn (by simp)
  | a :: b :: rest, occ, 0, _, h => by
    obtain ⟨out, hout⟩ := h.1
    exact ⟨occ, out, hout, fun p hp => Or.inl hp⟩
  | a :: b :: rest, occ, n + 1, hn, h => by
    obtain ⟨occ', out, hstep, hocc⟩ :=
      routeOK_step_occ (b :: rest) (insert a.1 occ) n (by simpa using hn) h.2
    refine ⟨occ', out, hstep, fun p hp => ?_⟩
    rcases hocc p hp with h1 | h1
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · right
        rw [h2]
        simp
      · exact Or.inl h2
    · right
      simp only [List.take_succ_cons, List.map_cons, List.mem_cons]
      exact Or.inr h1

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem route_length (r : ReceiverContext code) :
    (Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height).length =
        (r.retMoves hcode hseed).length + 1 := by
  have h := congrArg List.length (Tile.Construction.Intake.PreEntryScript.ret_moves_exit_eq
      (hcode := hcode)
    (hseed := hseed) r)
  simp only [List.length_append, List.length_singleton, List.length_map] at h
  exact h.symm

theorem moves_get (r : ReceiverContext code) (i : ℕ) (hi : i < (r.retMoves hcode hseed).length) :
    (r.retMoves hcode hseed)[i] =
      placeMove (hcode := hcode) (hseed := hseed) r
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i]'(by
          rw [route_length (hcode := hcode) (hseed := hseed)]; omega)) := by
  have h := Tile.Construction.Intake.PreEntryScript.ret_moves_exit_eq (hcode := hcode)
      (hseed := hseed) r
  have h2 := congrArg (fun l => l[i]?) h
  rw [List.getElem?_append_left hi, List.getElem?_map,
    List.getElem?_eq_getElem hi] at h2
  rw [List.getElem?_eq_getElem (by rw [route_length (hcode := hcode) (hseed := hseed)]; omega)]
    at h2
  exact Option.some.inj h2

theorem exit_get (r : ReceiverContext code) (i : ℕ)
    (hi : i = (r.retMoves hcode hseed).length) :
    Tile.Construction.Intake.PreEntryScript.retExit (hcode := hcode) (hseed := hseed) r =
      placeMove (hcode := hcode) (hseed := hseed) r
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i]'(by
          rw [route_length (hcode := hcode) (hseed := hseed)]; omega)) := by
  have h := Tile.Construction.Intake.PreEntryScript.ret_moves_exit_eq (hcode := hcode)
      (hseed := hseed) r
  have h2 := congrArg (fun l => l[i]?) h
  have hz : i - (r.retMoves hcode hseed).length = 0 := by omega
  rw [List.getElem?_append_right (by omega), hz, List.getElem?_map] at h2
  rw [List.getElem?_eq_getElem (l := Tile.Construction.Return.RetNativeJ.retRoute r.retWidth
      r.height)
    (by rw [route_length (hcode := hcode) (hseed := hseed)]; omega)] at h2
  exact Option.some.inj h2

theorem moves_take (r : ReceiverContext code) (i : ℕ) (hi : i ≤ (r.retMoves hcode hseed).length) :
    (r.retMoves hcode hseed).take i =
      ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height).take i).map
        (placeMove (hcode := hcode) (hseed := hseed) r) := by
  have h := Tile.Construction.Intake.PreEntryScript.ret_moves_exit_eq (hcode := hcode)
      (hseed := hseed) r
  have h2 := congrArg (List.take i) h
  rw [List.take_append_of_le_length hi, ← List.map_take] at h2
  exact h2

/-- A RET walk entry of the reference route is a template row. -/
theorem route_row (r : ReceiverContext code) (i : ℕ) (hi : i < (r.retMoves hcode hseed).length) :
    ∃ row, row ∈ Tile.Construction.Return.RetNativeJ.retRows ∧
      ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i]'(by
        rw [route_length (hcode := hcode) (hseed := hseed)]; omega)).2 = inventoryTileAt row := by
  have hw : i < (Tile.Construction.Return.WinnerReturnForced.mv
      (Tile.Construction.Return.WinnerReturnForced.walk r.retWidth r.height)).length := by
    have h := route_length (hcode := hcode) (hseed := hseed) r
    simp only [Tile.Construction.Return.RetNativeJ.retRoute, List.length_append,
        List.length_singleton] at h
    omega
  have hget : (Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i]'(by
      rw [route_length (hcode := hcode) (hseed := hseed)]; omega) =
      (Tile.Construction.Return.WinnerReturnForced.mv
          (Tile.Construction.Return.WinnerReturnForced.walk r.retWidth r.height))[i] := by
    simp only [Tile.Construction.Return.RetNativeJ.retRoute]
    rw [List.getElem_append_left hw]
  rw [hget]
  have hw' : i < (Tile.Construction.Return.WinnerReturnForced.walk r.retWidth r.height).length := by
    simpa [Tile.Construction.Return.WinnerReturnForced.mv] using hw
  refine ⟨((Tile.Construction.Return.WinnerReturnForced.walk r.retWidth r.height)[i]).row,
    Tile.Construction.Return.RetNativeJ.walk_row _ _ _ (List.getElem_mem hw'), ?_⟩
  simp only [Tile.Construction.Return.WinnerReturnForced.mv, List.getElem_map]
  rfl

/-- A RET blocker, transported, is a receiver need of every RET role. -/
theorem blocker_mem_Blk (r : ReceiverContext code) (i : Fin (r.retMoves hcode hseed).length)
    (p : Position 3) (hp : p ∈ Tile.Construction.Return.WinnerReturnForced.blockerSet r.retWidth
        r.height) :
    (r.retFrame hcode hseed).ρ p ∈
      (AuthSource.receiver r (.ret i) : AuthSource code hcode hseed).Blk := by
  unfold Tile.Construction.Return.WinnerReturnForced.blockerSet at hp
  obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change _ ∈ (needs hcode hseed (.receiver r .ret)).map Need.position
  unfold needs
  have need : (⟨.cut, (r.retFrame hcode hseed).ρ (Tile.Checker.TreeStock.pos cell.1 cell.2.1
      cell.2.2)⟩ : Need) ∈ receiverNeeds hcode hseed r .ret := by
    unfold receiverNeeds
    exact List.mem_map.mpr ⟨cell, hcell, rfl⟩
  exact List.mem_map.mpr ⟨_, need, rfl⟩

/-- A transported earlier route cell is a source-earlier RET move. -/
theorem prior_mem_Blk (r : ReceiverContext code) (i : Fin (r.retMoves hcode hseed).length)
    (p : Position 3)
    (hp : p ∈ ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height).take i.val).map
        Prod.fst) :
    (r.retFrame hcode hseed).ρ p ∈
      (AuthSource.receiver r (.ret i) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  change _ ∈ cellsBefore (r.retMoves hcode hseed) i.val
  unfold cellsBefore
  rw [moves_take (hcode := hcode) (hseed := hseed) r i.val (Nat.le_of_lt i.isLt), List.map_map]
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

theorem cd_first (r : ReceiverContext code) :
    ∃ h : 0 < (r.cdMoves hcode hseed).length,
      (r.cdMoves hcode hseed).get ⟨0, h⟩ = Tile.Construction.Intake.PreEntryScript.cdFirst
          (hcode := hcode)
        (hseed := hseed) r := by
  obtain ⟨rest, hrest⟩ := Tile.Construction.Intake.PreEntryScript.cd_moves_cons (hcode := hcode)
      (hseed := hseed) r
  have hlen : 0 < (r.cdMoves hcode hseed).length := by rw [hrest]; simp
  have hhead : (r.cdMoves hcode hseed)[0]? =
      some (Tile.Construction.Intake.PreEntryScript.cdFirst (hcode := hcode) (hseed := hseed)
          r) := by
    rw [hrest]
    rfl
  refine ⟨hlen, ?_⟩
  rw [List.get_eq_getElem]
  exact Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans hhead)

/-- **Receiver contact of every RET role.** -/
theorem ret_contact_proof (r : ReceiverContext code) (i : Fin (r.retMoves hcode hseed).length) :
    ReceiverContact (hcode := hcode) (hseed := hseed) r (.ret i) := by
  intro e t ht hpos
  obtain ⟨d, rfl⟩ := Tile.Construction.Return.RetContact.rotD_surjective 2 r.side e
  have hlen := route_length (hcode := hcode) (hseed := hseed) r
  have hi1 : i.val + 1 < (Tile.Construction.Return.RetNativeJ.retRoute r.retWidth
      r.height).length := by
    have := i.isLt
    omega
  have hparent : (ReceiverRole.ret i : ReceiverRole hcode hseed r).move =
      placeMove (hcode := hcode) (hseed := hseed) r
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val]'(by omega)) := by
    change (r.retMoves hcode hseed).get i = _
    rw [List.get_eq_getElem]
    exact moves_get (hcode := hcode) (hseed := hseed) r i.val i.isLt
  rw [hparent] at hpos ⊢
  obtain ⟨row, hrow, hrowEq⟩ := route_row (hcode := hcode) (hseed := hseed) r i.val i.isLt
  dsimp only [placeMove] at hpos
  rw [hrowEq] at hpos
  obtain ⟨k, hk, htk, hrecv⟩ := star_receiver r.side row hrow d t ht hpos
  obtain ⟨occ', out, hstep, hocc⟩ := routeOK_step_occ _ _ i.val hi1
    (Tile.Construction.Return.RetNativeJ.retRoute_ok r.retWidth r.height)
  have hrecv' : inventoryTileAt k ∈ indexedIncoming Tile.Construction.Return.RetNativeJ.refRet
      Tile.Construction.Return.Generated.portIndex
      ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val]'(by omega)).2
          d := by
    rw [← Tile.Construction.Return.Generated.receivers_eq Tile.Construction.Return.RetNativeJ.refRet
        Tile.Construction.Return.RetNativeJ.refRet_glue,
      hrowEq]
    exact hrecv
  have hstepρ : ∀ (p : Position 3) (dir : Direction 3),
      nbr ((r.retFrame hcode hseed).ρ p) (rotD 2 r.side dir) =
        (r.retFrame hcode hseed).ρ (nbr p dir) := fun p dir =>
    ((r.retFrame hcode hseed).step p dir).symm
  by_cases hd : d = out
  · subst hd
    right
    have hsingle := hstep.2.2.1
    rw [hsingle] at hrecv'
    have htile : inventoryTileAt k =
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val + 1]'hi1).2 :=
      Finset.mem_singleton.mp hrecv'
    have hnext : (nbr (placeMove (hcode := hcode) (hseed := hseed) r
          ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val]'(by omega))).1
              (rotD 2 r.side d),
        t) =
        placeMove (hcode := hcode) (hseed := hseed) r
          ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val + 1]'hi1) := by
      unfold placeMove
      rw [hstepρ, htk, htile]
      congr 2
      exact hstep.1
    rw [hnext]
    by_cases hlast : i.val + 1 < (r.retMoves hcode hseed).length
    · refine ⟨.ret ⟨i.val + 1, hlast⟩, ReceiverEdge.ret i ⟨i.val + 1, hlast⟩ rfl, ?_⟩
      change (r.retMoves hcode hseed).get ⟨i.val + 1, hlast⟩ = _
      rw [List.get_eq_getElem]
      exact moves_get (hcode := hcode) (hseed := hseed) r (i.val + 1) hlast
    · have hend : i.val + 1 = (r.retMoves hcode hseed).length := by
        have := i.isLt
        omega
      obtain ⟨h0, hcd⟩ := cd_first (hcode := hcode) (hseed := hseed) r
      refine ⟨.cd ⟨0, h0⟩, ReceiverEdge.retCd i ⟨0, h0⟩ hend rfl, ?_⟩
      change (r.cdMoves hcode hseed).get ⟨0, h0⟩ = _
      rw [hcd, ← Tile.Construction.Intake.PreEntryScript.ret_exit_eq_cd_first]
      exact exit_get (hcode := hcode) (hseed := hseed) r (i.val + 1) hend
  · left
    rcases hstep.2.2.2 d hd with hocc' | hempty
    · change nbr ((r.retFrame hcode hseed).ρ
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val]'(by omega)).1)
            (rotD 2 r.side d) ∈ _
      rw [hstepρ]
      rcases hocc _ hocc' with hb | hpr
      · exact blocker_mem_Blk (hcode := hcode) (hseed := hseed) r i _ hb
      · exact prior_mem_Blk (hcode := hcode) (hseed := hseed) r i _ hpr
    · rw [hempty] at hrecv'
      exact absurd hrecv' (Finset.notMem_empty _)

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Return.RetRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.RetRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Select.InteriorLift in
open Tile.Construction.Tower.PredCell in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Return.Generated (Label inventoryTileAt) in
open Tile.Construction.Return.RetNativeJ (rotD fN) in
open Tile.Construction.Return.RetResidue (fS) in
open Tile.Construction.Return.RetLabels in
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile) in
open Tile.Construction.Race.Labels (theta raceTile OutHead) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (r : ReceiverContext code) (i : Fin (r.retMoves hcode hseed).length),
    ReceiverContact (hcode := hcode) (hseed := hseed) r (.ret i) :=
  @Tile.Construction.Return.RetRegistration.ret_contact_proof
end
