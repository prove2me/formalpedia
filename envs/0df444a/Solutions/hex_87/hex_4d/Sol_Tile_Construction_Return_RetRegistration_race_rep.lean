-- Prove2me | solution 1 for Tile.Construction.Return.RetRegistration.race_rep
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:43:15.289462+00:00
-- url     : https://prove2.me/submissions/587bc04f-5dad-4833-8de1-79e06cfdbe22

import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows
import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Definitions.hex_de.hex_d3.Def_Tile_Construction_Return_RetResidue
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

/-- The RET_START rows are distinct. -/
theorem startRows_nodup : startRows.Nodup := by
  decide +kernel

/-- RET_START has 92 cells. -/
theorem length_startT : startT.length = 92 := by
  have h : startRows.length = 92 := by decide +kernel
  rw [← h, ← startT_rows, List.length_map]

end Tile.Construction.Return.WinnerReturnForced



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

section Injective

open Tile.Construction.Return.BodyGrammar

open Tile.Construction.Labels.SourceSpell (ChainFamily)

end Injective

end Tile.Construction.Return.LabelShape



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

theorem perm_symm_rot (j : Fin 4) (x : Direction 3) :
    (Tile.Construction.Family.FrameAction.dirPerm (rhoPow j.val)).symm
      ((rhoPow j.val).rotateDirection x) = x := by
  change (rhoPow j.val).inverse.rotateDirection _ = _
  rw [QuarterTurn.rotateDirection_inverse]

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

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- **The face law.** -/
theorem raceTile_theta (j s : Fin 4) (r : Role) (d : Direction 3) :
    raceTile j s r (theta j s d) = (nativeTile r d).map (raceLabel j s) := by
  unfold raceTile theta raceLabel
  rw [Tile.Construction.Frames.Frozen.tile_apply,
      Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  simp only [Race55Source.rot, Equiv.symm_apply_apply, Option.map_map]
  rfl

theorem theta_surjective (j s : Fin 4) (e : Direction 3) :
    theta j s ((Race55Source.rot s).symm ((Race55Source.rot j).symm e)) = e := by
  unfold theta
  simp only [Equiv.apply_symm_apply]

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

-- source: Tile.Construction.Return.CdInstalledRepair
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdInstalledRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (Port Role sourceFaces xp xm yp ym zp zm)

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn startT)

open Tile.Construction.Return.RetNativeJ (fN sideImg sideName rotD fN_face)

open Tile.Construction.Return.RetResidue (fS)

noncomputable section

section StartSearch

attribute [local irreducible] Tile.Construction.Return.Generated.startT

end StartSearch

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end TextCertificates

theorem rotD_surjective (frame s : Fin 4) :
    Function.Surjective (rotD frame s) := by
  intro d
  refine ⟨(Tile.Construction.Native.QT.rhoPow s.val).inverse.rotateDirection
    ((Tile.Construction.Native.QT.rhoPow frame.val).inverse.rotateDirection d), ?_⟩
  simp only [rotD, QuarterTurn.rotateDirection_inverse_right]

end

end Tile.Construction.Return.CdInstalledRepair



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

/-- No stripped label contains `'#'`. -/
theorem stripped_no_hash : ∀ k : Label, '#' ∉ (stripped k).toList := by
  intro k
  rw [← stripDriver_eq_stripped]
  exact Tile.Construction.Return.LabelShape.stripDriver_noHashChar k

theorem stripped_zero : stripped 0 = "c43-r1-win-climb[in]" := by
  simp [stripped]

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

theorem suffix_two : Tile.Construction.Frames.Frozen.suffix 2 = "@F2" := by decide

theorem spellL_eq (s : Fin 4) (k : Label) :
    spellL s k = (stripped k ++ tag s) ++ "@F2" := by
  unfold spellL Tile.Construction.Frames.Frozen.label
  rw [sideName_repairName, suffix_two]

/-- `fN 2 s` renames faces by `spellL s` (restatement of
`Tile.Construction.Return.RetNativeJ.fN_face`). -/
theorem fN_face (s : Fin 4) (t : Tile.Construction.Return.Generated.PhysicalTile)
    (e : Direction 3) :
    Tile.Construction.Return.RetNativeJ.fN 2 s t (Tile.Construction.Return.RetNativeJ.rotD 2 s e) =
        (t e).map (spellL s) :=
  Tile.Construction.Return.RetNativeJ.fN_face 2 s t e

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

/-- **The claim row `72` is the coded typed RACE55 `claim` tile.** -/
theorem claim_faces : ∀ e : Direction 3,
    inventoryTileAt 72 e = (nativeTile .claim e).map code := by
  decide +kernel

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

/-- **The native spelling of a coded RET-side label is the framed RACE55 spelling.** -/
theorem spellL_code (s : Fin 4) {b : BaseLabel} (hb : RetKind b) :
    spellL s (code b) = Tile.Construction.Frames.Frozen.label 2
        (Tile.Construction.Race.Race55Source.spell (s, b)) := by
  rw [spellL_eq, stripped_code hb]
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix tag
  rw [suffix_two]

theorem retKind_claim (e : Direction 3) (b : BaseLabel)
    (h : nativeTile .claim e = some b) : RetKind b := by
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | claimIn => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | claimOut => exact Or.inl rfl

/-- The face `rotD 2 s e` of the framed RACE55 tile of role `r` on side `s`. -/
theorem framed_face (s : Fin 4) (r : Role) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile 2 (stringFamily.gen (s, r)) (rotD 2 s e) =
      (nativeTile r e).map (fun b => Tile.Construction.Frames.Frozen.label 2
          (Tile.Construction.Race.Race55Source.spell (s, b))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  unfold Tile.Construction.Return.RetNativeJ.rotD
  rw [Tile.Construction.Family.GateFibre2.perm_symm_rot,
      Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  dsimp only
  rw [Tile.Construction.Family.GateFibre2.perm_symm_rot, Option.map_map]
  rfl

theorem findIdx_eq_of {α : Type} (l : List α) (p : α → Bool) (k : ℕ) (hk : k < l.length)
    (hpk : p (l[k]'hk) = true)
    (hbefore : ∀ j (hj : j < k), p (l[j]'(Nat.lt_trans hj hk)) = false) :
    l.findIdx? p = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  exact ⟨hk, hpk, fun j hj => by simp [hbefore j hj]⟩

theorem startRows_nodup : (startT.map Entry.row).Nodup := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  exact Tile.Construction.Return.WinnerReturnForced.startRows_nodup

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

theorem ain0_not_start : (199 : ℕ) ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : (199 : ℕ) ∉ Tile.Construction.Return.WinnerReturnForced.startRows := by decide +kernel
  exact h

theorem claim_not_start : (72 : ℕ) ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : (72 : ℕ) ∉ Tile.Construction.Return.WinnerReturnForced.startRows := by decide +kernel
  exact h

/-- **`fS 2 s` on the `k`-th RET_START row is the framed RACE55 `start k` tile.** -/
theorem fS_start (s : Fin 4) (k : Fin 92) :
    fS 2 s (inventoryTileAt (startRow k)) =
      Tile.Construction.Frames.Frozen.tile 2 (stringFamily.gen (s, .start k)) := by
  have hk : k.val < startT.length := by rw [startT_length]; exact k.isLt
  unfold fS
  rw [findIdx_eq_of startT _ k.val hk (by apply decide_eq_true; rw [startRow_eq]) ?before]
  · dsimp only
    rw [dif_pos k.isLt]
  case before =>
    intro j hj
    apply decide_eq_false
    intro heq
    have hrow := inventoryTileAt_inj (start_row_lt _ (List.getElem_mem _)) (startRow_lt k) heq
    rw [startRow_eq] at hrow
    have hj' : j < (startT.map Entry.row).length := by simp; omega
    have hk' : k.val < (startT.map Entry.row).length := by simp; exact hk
    have hnd := (List.getElem_inj (xs := startT.map Entry.row) (h₀ := hj') (h₁ := hk')
      startRows_nodup).mp (by simp only [List.getElem_map]; exact hrow)
    omega

/-- **`fS 2 s` on a row that is neither a RET_START row nor the AIN row is `fN 2 s`.** -/
theorem fS_nonstart (s : Fin 4) {i : ℕ} (hi : i < 305) (hns : i ∉ startT.map Entry.row)
    (h199 : i ≠ 199) :
    fS 2 s (inventoryTileAt i) = fN 2 s (inventoryTileAt i) := by
  unfold fS
  rw [List.findIdx?_eq_none_iff.mpr ?none]
  · dsimp only
    rw [if_neg]
    intro heq
    exact h199 (inventoryTileAt_inj hi (by decide) heq)
  case none =>
    intro e he
    apply decide_eq_false
    intro heq
    have hrow := inventoryTileAt_inj (start_row_lt e he) hi heq
    exact hns (hrow ▸ List.mem_map_of_mem he)

/-- **`fS 2 s` on the AIN row is the framed RACE55 `ain0` tile.** -/
theorem fS_ain0 (s : Fin 4) :
    fS 2 s (inventoryTileAt 199) = Tile.Construction.Frames.Frozen.tile 2
        (stringFamily.gen (s, .ain0)) := by
  unfold fS
  rw [List.findIdx?_eq_none_iff.mpr ?none]
  · dsimp only
    rw [if_pos (show inventoryTileAt 199 = inventoryTileAt
        Tile.Construction.Return.RoleData.ain0.val from rfl)]
  case none =>
    intro e he
    apply decide_eq_false
    intro heq
    have hrow := inventoryTileAt_inj (start_row_lt e he) (by decide) heq
    exact ain0_not_start (hrow ▸ List.mem_map_of_mem he)

/-- **`fS 2 s` on the claim row `72` is the framed RACE55 claim tile.** -/
theorem fS_claim (s : Fin 4) :
    fS 2 s (inventoryTileAt 72) = Tile.Construction.Frames.Frozen.tile 2
        (stringFamily.gen (s, .claim)) := by
  rw [fS_nonstart s (by decide) claim_not_start (by decide)]
  funext d
  obtain ⟨e, rfl⟩ := Tile.Construction.Return.CdInstalledRepair.rotD_surjective 2 s d
  rw [Tile.Construction.Return.RetLabels.fN_face, framed_face, claim_faces, Option.map_map]
  cases h : nativeTile .claim e with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Function.comp_apply]
    rw [spellL_code s (retKind_claim e b h)]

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

open Tile.Construction.Family.Owners

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

open Tile.Construction.Race.Labels

open Tile.Construction.Race.Spell

open Tile.Construction.Race.RetFibre

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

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

end Tile.Construction.Return.RetContact



end

-- source: Tile.Construction.Return.RetRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

open Tile.Construction.Race.Labels (theta raceTile OutHead)

noncomputable section

theorem baseSpell_climb : Tile.Construction.Race.Race55Source.baseSpell .climb =
    "c43-r1-win-climb[in]" := by
  rw [← stripped_code_climb]
  exact stripped_zero

/-- A RACE55 role receiving a RET-namespace or climb label is a RET stock row. -/
theorem race_rep_proof (s : Fin 4) (r : Role) (f : Direction 3) (y : String)
    (hy : RetNs y ∨ y = "c43-r1-win-climb[in]") (hyh : '#' ∉ y.toList)
    (h : raceTile 2 s r f = some ((y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix 2)) :
    ∃ k, k < 305 ∧ raceTile 2 s r = fS 2 s (inventoryTileAt k) := by
  obtain ⟨d', rfl⟩ : ∃ d', theta 2 s d' = f := ⟨_, Tile.Construction.Race.Labels.theta_surjective 2
      s f⟩
  rw [Tile.Construction.Race.Labels.raceTile_theta] at h
  obtain ⟨b, hb, hbl⟩ := Option.map_eq_some_iff.mp h
  rw [Tile.Construction.Race.RetFibre.target_eq] at hbl
  obtain ⟨hs, -, -⟩ := Tile.Construction.Race.RetFibre.tag_parse_frame
      (Tile.Construction.Family.Owners.baseSpell_no_hash b) hyh
    s 2 s 2 hbl
  have hb' : (∃ k, b = .startEdge k) ∨ b = .aEntry ∨ b = .ainEdge0 ∨ b = .climb := by
    rcases hy with hy | hy
    · rcases Tile.Construction.Return.RetContact.retNs_baseSpell b (hs ▸ hy) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · right; right; right
      apply Tile.Construction.Race.Spell.baseSpell_inj_out (b := .climb) trivial
      rw [hs, hy, baseSpell_climb]
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp hb
  cases hp with
  | forkGuide p => rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;> cases h1
  | forkReset p => rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;> cases h1
  | forkLaunch p => rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;> cases h1
  | apexIn p k =>
    exfalso
    rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;>
      (unfold Tile.Construction.Race.Race55Source.aInLabel at h1; split at h1 <;> cases h1)
  | apexOut p k =>
    exfalso
    rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;>
      (unfold Tile.Construction.Race.Race55Source.aOutLabel at h1; split at h1 <;> cases h1)
  | claimIn => rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;> cases h1
  | claimOut => exact ⟨72, by decide, (fS_claim s).symm⟩
  | startIn k => exact ⟨startRow k, startRow_lt k, (fS_start s k).symm⟩
  | startOut k => exact ⟨startRow k, startRow_lt k, (fS_start s k).symm⟩
  | ainIn => exact ⟨199, by decide, (fS_ain0 s).symm⟩
  | ainOut => exact ⟨199, by decide, (fS_ain0 s).symm⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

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
open Tile.Construction.Return.Generated (Label inventoryTileAt) in
open Tile.Construction.Return.RetNativeJ (rotD fN) in
open Tile.Construction.Return.RetResidue (fS) in
open Tile.Construction.Return.RetLabels in
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile) in
open Tile.Construction.Race.Labels (theta raceTile OutHead) in
theorem solution :
    ∀ (s : Fin 4) (r : Role) (f : Direction 3) (y : String)
    (hy : RetNs y ∨ y = "c43-r1-win-climb[in]") (hyh : '#' ∉ y.toList)
    (h : raceTile 2 s r f = some ((y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix 2)),
    ∃ k, k < 305 ∧ raceTile 2 s r = fS 2 s (inventoryTileAt k) :=
  @Tile.Construction.Return.RetRegistration.race_rep_proof
end
