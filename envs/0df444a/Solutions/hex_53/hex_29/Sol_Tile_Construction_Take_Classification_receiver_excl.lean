-- Prove2me | solution 1 for Tile.Construction.Take.Classification.receiver_excl
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:09:58.008844+00:00
-- url     : https://prove2.me/submissions/ae84117f-39c2-453a-a831-85b02eb63304

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
import Definitions.hex_d8.hex_08.Def_Tile_Construction_Take_Classification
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

-- source: Tile.Construction.Labels.ProbeTailStringReplacePrefix
section

set_option autoImplicit false

open String String.Slice.Pattern String.Slice.Pattern.Model

namespace Tile.Construction.Labels.ProbeTailStringReplacePrefix

theorem slice_concat (s : String.Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
        (s.slice a c (String.Slice.Pos.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, String.Slice.toByteArray_copy_slice]
  symm
  apply ByteArray.extract_eq_extract_append_extract
  · exact hab
  · exact hbc

/-- Induct along the valid search partition: no match begins before the chosen
boundary, so all bytes before that boundary are copied unchanged. -/
theorem steps_prefix (s : String.Slice) (pat r : String) (pos : s.Pos)
    (xs : List (SearchStep s)) (hv : IsValidSearchFrom pat pos xs)
    (bound : s.Pos) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, renderSteps s r xs = (s.slice pos bound hb).copy ++ tail := by
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [renderSteps]⟩
  | @matched xs a b hm hv ih =>
    have he : a = bound := by
      by_contra h
      exact hn a (by grind) (by grind) hm.matchesAt
    subst bound
    exact ⟨renderSteps s r (.matched a b :: xs), by simp [String.Slice.copy_slice_self]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : bound ≤ b
    · refine ⟨(s.slice bound b hbb).copy ++ renderSteps s r xs, ?_⟩
      change (s.slice! a b).copy ++ renderSteps s r xs = _
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      rw [← String.append_assoc, slice_concat s a bound b hb hbb]
    · have hbb : b ≤ bound := by grind
      obtain ⟨tail, ht⟩ := ih hbb (fun q hq hqb => hn q (by grind) hqb)
      refine ⟨tail, ?_⟩
      change (s.slice! a b).copy ++ renderSteps s r xs = _
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      rw [ht, ← String.append_assoc, slice_concat]

theorem fold_render (s : Slice) (r : String) (xs : List (SearchStep s)) (acc : String) :
    xs.foldl (fun a x => a ++ renderStep s r x) acc = acc ++ renderSteps s r xs := by
  induction xs generalizing acc with
  | nil => simp [renderSteps]
  | cons x xs ih => simp [List.foldl_cons, ih, renderSteps, String.append_assoc]

/-- The library replacement fold equals concatenation of rendered search steps. -/
theorem replace_render (s : Slice) (pat r : String) :
    s.replace pat r = renderSteps s r (ToForwardSearcher.toSearcher pat s).toList := by
  unfold Slice.replace
  trans (ToForwardSearcher.toSearcher pat s).fold
    (fun a x => a ++ renderStep s r x) ""
  · congr 1
    funext a x
    cases x <;> simp [renderStep, String.appendSlice_eq, ToSlice.toSlice]
  · rw [← Std.Iter.foldl_toList, fold_render]
    simp

/-- Transfer the search-model invariant to the actual replacement operation. -/
theorem replace_prefix_of_no_match (s : Slice) (pat r : String) (hp : pat ≠ "")
    (bound : s.Pos)
    (hn : ∀ q, q < bound → ¬ MatchesAt pat q) :
    ∃ tail, s.replace pat r = (s.sliceTo bound).copy ++ tail := by
  obtain ⟨tail, ht⟩ := steps_prefix s pat r s.startPos _
    ((ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList s) bound
    (Slice.Pos.startPos_le _) (fun q _ hq => hn q hq)
  refine ⟨tail, ?_⟩
  rw [replace_render, ht, Slice.slice_startPos]

/-- Replacing a nonempty needle preserves a prefix when the needle's first
byte does not occur in that prefix.  This public form is shared by the LFT
copy proof and the RET side-label transport. -/
theorem replace_prefix_of_first_byte (p tail pat r : String)
    (hp : 0 < pat.toByteArray.size)
    (hn : ∀ i (hi : i < p.toByteArray.size), p.toByteArray[i] ≠ pat.toByteArray[0]) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  have hpat : pat ≠ "" := by
    intro he
    subst pat
    contradiction
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, q < bound → ¬ MatchesAt pat q := by
    intro q hq hm
    have hqi : q.offset.byteIdx < p.toByteArray.size := hq
    obtain ⟨hs, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    have hzero := hb 0 hp
    simp only [Nat.add_zero] at hzero
    simp only [he, String.toByteArray_append] at hzero
    rw [ByteArray.getElem_append_left hqi] at hzero
    exact hn _ hqi hzero.symm
  obtain ⟨rest, hrest⟩ := replace_prefix_of_no_match s pat r hpat bound hno
  refine ⟨rest, ?_⟩
  change s.replace pat r = p ++ rest
  rw [hrest, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Tile.Construction.Labels.ProbeTailStringReplacePrefix



end

-- source: Tile.Checker.Q6LabelDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.Q6LabelDescriptor

/-- Prefix separation survives arbitrary text after the fixed head. -/
theorem separated_append {q h : List Char}
    (hq : ¬ q <+: h ∧ ¬ h <+: q) (tail : List Char) :
    ¬ q <+: h ++ tail ∧ ¬ h ++ tail <+: q := by
  constructor
  · intro hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append h tail) with h1 | h2
    · exact hq.1 h1
    · exact hq.2 h2
  · intro hp
    exact hq.2 ((List.prefix_append h tail).trans hp)

end Tile.Checker.Q6LabelDescriptor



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

/-- Kept prefix of a search (the kept-prefix part of the `Tile.Construction.Return.RetReplacePrefix`
argument). -/
theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, slice_concat]

/-- A search with no match in `[pos, bound)` and a match `[bound, finish)` renders the slice
`[pos, bound)`, then the replacement, then the rendering of a valid search from `finish`. -/
theorem output_hit (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound finish : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q)
    (hm : IsLongestMatchAt pat bound finish) :
    ∃ ys, IsValidSearchFrom pat finish ys ∧
      output r xs = (s.slice pos bound hb).copy ++ (r ++ output r ys) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact False.elim ((Std.not_lt_of_ge finish.le_endPos) hm.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    have hbf : b = finish := hab.eq hm
    subst hbf
    refine ⟨xs, hv, ?_⟩
    simp [output, chunk]
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨ys, hys, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨ys, hys, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      exact False.elim (hnom bound hb hlt hm.matchesAt)

/-- **Hit, then prefix kept.** No match starts in `A`; `pat` follows; no match starts in `Q`.
The rendering is `A`, the replacement, then `Q` and an unknown remainder. -/
theorem replace_hit_keep (A pat Q T r : String) (hpat : pat ≠ "")
    (hA : NoStartIn A pat) (hQ : NoStartIn Q pat) :
    ∃ T', (A ++ (pat ++ (Q ++ T))).replace pat r = A ++ (r ++ (Q ++ T')) := by
  let s := (A ++ (pat ++ (Q ++ T))).toSlice
  have he : s.copy = A ++ (pat ++ (Q ++ T)) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ (Q ++ T) := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have he'' : s.copy = ((A ++ pat) ++ Q) ++ T := he'.trans (String.append_assoc ..).symm
  let bound2 := Slice.Pos.ofEqAppend he''
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hfb : finish ≤ bound2 := by
    change (A ++ pat).utf8ByteSize ≤ (A ++ pat ++ Q).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = ((A ++ pat) ++ Q).toByteArray ++ T.toByteArray := by
    rw [he'', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < bound2 → ¬ MatchesAt pat q := by
    intro q hq hq2
    have hlo : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hhi : q.offset.byteIdx < (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ pat ++ Q).utf8ByteSize := hq2
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s Q _ hQ _ q hlo hhi
    intro i hi
    have hsz : ((A ++ pat) ++ Q).toByteArray.size =
        (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      simp [String.toByteArray_append, ByteArray.size_append]
    rw [key1, getElem?_pos (((A ++ pat) ++ Q).toByteArray ++ T.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos Q.toByteArray i hi, ByteArray.getElem_append_left (by omega)]
    simp only [String.toByteArray_append]
    rw [ByteArray.getElem_append_right (by simp)]
    congr 2
    simp
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨ys, hys, hout⟩ := output_hit pat r hpat s s.startPos bound finish _ hv
    (Slice.Pos.startPos_le _) hno1 hm
  obtain ⟨T', hT'⟩ := keep_from pat r hpat s finish bound2 ys hys hfb hno2
  refine ⟨T', ?_⟩
  have hQ' : (s.slice finish bound2 hfb).copy = Q := by
    have hh := slice_concat s s.startPos finish bound2 (Slice.Pos.startPos_le _) hfb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he'').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq] at hh
    exact (String.append_right_inj (A ++ pat)).mp hh
  rw [replace_of_certificate _ pat r hpat _ hv, hout, hT', hQ', Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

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

-- source: Tile.Construction.Return.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Return.DescriptorFacts

open Tile.Construction.Return.Source

/-- A separating fixed prefix remains separating after arbitrary payload. -/
theorem sep_append {s : String} (h : Sep s) (body : String) : Sep (s ++ body) := by
  have hs := Tile.Checker.Q6LabelDescriptor.separated_append
    (q := ("c43-r1-BF" : String).toList) (h := s.toList) ⟨h.2, h.1⟩ body.toList
  exact ⟨by simpa only [String.toList_append] using hs.2,
    by simpa only [String.toList_append] using hs.1⟩

/-- Native RET spellings are disjoint from BF by their fixed constructor head. -/
theorem spell_sep (label : SourceLabel) : Sep label.spell := by
  cases label with
  | prbClimb => decide
  | seedLink => decide
  | centre => decide
  | retWire body =>
      exact sep_append (s := "c43-r1-RET:") (by decide) ("ret[" ++ (body ++ "]"))

/-- Removing the RET driver prefix keeps a separating `c43-r1-ret[` head,
even when the unknown wire body contains more replacement matches. -/
theorem stripped_wire_sep (body : String) :
    Sep (Tile.Construction.Return.SourceDecomposition.stripDriver
        (SourceLabel.retWire body).spell) := by
  have hne : (SourceLabel.retWire body).spell ≠ "c43-r1-PRB:win-climb[in]" := by
    intro he
    have hp : ("c43-r1-RET:" : String).toList <+:
        (SourceLabel.retWire body).spell.toList := by
      change ("c43-r1-RET:" : String).toList <+:
        ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).toList
      rw [String.toList_append]
      exact List.prefix_append _ _
    rw [he] at hp
    exact (by decide : ¬ ("c43-r1-RET:" : String).toList <+:
      ("c43-r1-PRB:win-climb[in]" : String).toList) hp
  obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
    "" "c43-r1-RET:" "ret[" (body ++ "]") "c43-r1-"
    (by decide) (by decide) (by decide)
  simp only [String.empty_append] at ht
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg hne]
  change Sep (("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).replace
    "c43-r1-RET:" "c43-r1-")
  rw [ht]
  simpa only [String.append_assoc] using
    sep_append (s := "c43-r1-" ++ "ret[") (by decide) tail

/-- The original repaired-spelling predicate holds for every descriptor. -/
theorem stripped_sep (label : SourceLabel) :
    Sep (Tile.Construction.Return.SourceDecomposition.stripDriver label.spell) := by
  cases label with
  | prbClimb => decide
  | seedLink =>
      obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
        "" "c43-r1-RET:" "seed-link" "" "c43-r1-"
        (by decide) (by decide) (by decide)
      simp only [String.empty_append] at ht
      change Sep (("c43-r1-RET:" ++ ("seed-link" ++ "")).replace "c43-r1-RET:" "c43-r1-")
      rw [ht]
      simpa only [String.append_assoc] using
        sep_append (s := "c43-r1-" ++ "seed-link") (by decide) tail
  | centre =>
      obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
        "" "c43-r1-RET:" "R5-centre-port[]" "" "c43-r1-"
        (by decide) (by decide) (by decide)
      simp only [String.empty_append] at ht
      change Sep (("c43-r1-RET:" ++ ("R5-centre-port[]" ++ "")).replace "c43-r1-RET:" "c43-r1-")
      rw [ht]
      simpa only [String.append_assoc] using
        sep_append (s := "c43-r1-" ++ "R5-centre-port[]") (by decide) tail
  | retWire body => exact stripped_wire_sep body

/-- The complete old RET dictionary premise, with no finite dictionary scan. -/
theorem retCodebookBF :
    ∀ k : Fin 290, Sep (Tile.Construction.Return.RoleData.labelName k) ∧
      Sep (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) := by
  intro k
  exact ⟨spell_sep (Tile.Construction.Return.RoleData.decode k),
      stripped_sep (Tile.Construction.Return.RoleData.decode k)⟩

end Tile.Construction.Return.DescriptorFacts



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

/-- No byte of a stripped label is `#`. -/
theorem stripDriver_noHash (k : Fin 290) :
    NoByte 35 (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)) := by
  rcases stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, hr⟩ <;> rw [he]
  · decide +kernel
  · exact NoByte.append (NoByte.append (by decide +kernel) (retStem_piece hs).2.1) hr.2.1

section Injective

open Tile.Construction.Return.BodyGrammar

open Tile.Construction.Labels.SourceSpell (ChainFamily)

end Injective

end Tile.Construction.Return.LabelShape



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

end Tile.Construction.Labels.LabelOwnershipR1Gates



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

theorem race55_base_prefix (b : Tile.Construction.Race.Race55Source.BaseLabel) :
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "guide-fork" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "reset-start" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "north" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "edge" ++ "[" ++ rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "R5-centre-port" ++
        "[" ++ rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "win-climb" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "ret" ++ "[" ++
        rest) := by
  have hrlab : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.rlab fam args =
        "c43-r1-" ++ fam ++ "[" ++ (String.intercalate "," args ++ "]") := by
    intro fam args
    simp [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
        String.append_assoc]
  cases b with
  | guideFork p =>
      exact Or.inl ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _
                              _⟩
  | resetTerminal p => exact Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)
  | launchNorth p => exact Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩))
  | apexEdge p k => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)))
  | centre => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩))))
  | climb => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)))))
  | startEdge k => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell,
          Tile.Construction.Labels.SourceSpell.chain]; exact hrlab _ _⟩)))))
  | aEntry => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)))))
  | ainEdge0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell,
          Tile.Construction.Labels.SourceSpell.chain]; exact hrlab _ _⟩)))))

/-- The four prefix facts a label needs for `not_XLabel_of_prefix` at `n = 8`,
packaged so they can be carried through `Tile.Construction.Frames.Frozen`/`.replace` wrappers
before the single closing application. -/
theorem prefixSafe_append {k : String} (tail : String)
    (hpos : 1 ≤ k.toList.length) (hS : k.toList.take 1 ≠ ['S'])
    (hn1 : 8 ≤ k.toList.length)
    (hD : k.toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8) :
    1 ≤ (k ++ tail).toList.length ∧ (k ++ tail).toList.take 1 ≠ ['S'] ∧
      8 ≤ (k ++ tail).toList.length ∧
      (k ++ tail).toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8 := by
  rw [String.toList_append]
  have h1 : (k.toList ++ tail.toList).take 1 = k.toList.take 1 := by
    rw [List.take_append, show (1 : Nat) - k.toList.length = 0 by omega, List.take_zero,
      List.append_nil]
  have h8 : (k.toList ++ tail.toList).take 8 = k.toList.take 8 := by
    rw [List.take_append, show (8 : Nat) - k.toList.length = 0 by omega, List.take_zero,
      List.append_nil]
  refine ⟨?_, by rwa [h1], ?_, by rwa [h8]⟩ <;>
    · simp only [List.length_append]; omega

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

theorem stripDriver_prefix_safe (k : Fin 290) :
    1 ≤ (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.take 1 ≠ ['S'] ∧
      8 ≤ (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  rcases Tile.Construction.Return.LabelShape.stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, -⟩ <;>
    rw [he]
  · decide +kernel
  · rcases hs with rfl | rfl | rfl <;>
      exact prefixSafe_append rest (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

/-- No byte of `stripDriver (labelName k)` is the `'#'` that opens the
`#side0` needle: the label grammar's literals contain no `#`, and `stripDriver`
only replaces the leading tag or substitutes the one PRB literal. -/
theorem stripDriver_no_hash (k : Fin 290) :
    ∀ i (_ : i < (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toByteArray.size),
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toByteArray[i] ≠
        ("#side0" : String).toByteArray[0] := by
  have hhash : ("#side0" : String).toByteArray[0] = 35 := by decide +kernel
  have hnb : NoByte 35 (Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.RoleData.labelName k)) :=
    Tile.Construction.Return.LabelShape.stripDriver_noHash k
  intro i hi
  rw [hhash]
  exact hnb i hi

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end Replace

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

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

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A stemmed label is not in the BF namespace.** -/
theorem Stem.not_BFNs {ℓ : String} (h : Stem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  have hp : p.toList <+: (p ++ rest).toList := by
    rw [String.toList_append]; exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp hb with h' | h'
  · exact h1 h'
  · exact h2 h'

set_option linter.unusedSimpArgs false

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

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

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

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

theorem BStem.append {ℓ : String} (h : BStem ℓ) (x : String) : BStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem BStem.not_BFNs {ℓ : String} (h : BStem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  rcases List.prefix_or_prefix_of_prefix hb (prefix_append_str p rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Take.LastClosed
section

set_option autoImplicit false

namespace Tile.Construction.Take.LastClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind xp zp)

open Tile.Construction.Native.SelectClassifier (selectData commitKind commitTile renderSelect renderedCommit storeClass)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel SourceWrite StateName wrap_eq)

theorem storeLabel_head (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    ∃ R, storeLabel d p bp s t = storeHead d ++ R := by
  have hlit : ":north[north17[base,store[" = ":north[north17[base," ++ ("store" ++ "[") := by
    decide
  unfold storeLabel
  rw [wrap_eq]
  unfold Tile.Construction.Labels.SourceSpell.lab
  generalize String.intercalate "," _ = I
  exact ⟨I ++ "]" ++ "]]", by simp only [storeHead, hlit, String.append_assoc]⟩

/-- A framed store label of side `d` is `DigitBF d`. -/
theorem storeLabel_digit (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName)
    (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.DigitBF d (Tile.Construction.Frames.Frozen.label j
        (storeLabel d p bp s t)) := by
  obtain ⟨R, hR⟩ := storeLabel_head d p bp s t
  refine ⟨":north[north17[base,store[" ++ R ++ Tile.Construction.Frames.Frozen.suffix j, ?_⟩
  unfold Tile.Construction.Frames.Frozen.label
  rw [hR]
  simp only [storeHead, Tile.Construction.Labels.SelExhaustion.bfStem, String.append_assoc]

end Tile.Construction.Take.LastClosed



end

-- source: Tile.Construction.Labels.LabelHead
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelHead

open Tile.ATAM Tile.Geometry

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

theorem NB.append {l : String} (h : NB l) (x : String) : NB (l ++ x) := by
  rcases h with h | h | ⟨p, rest, hp, rfl⟩
  · exact Or.inl (h.append x)
  · exact Or.inr (Or.inl (h.append x))
  · exact Or.inr (Or.inr ⟨p, rest ++ x, hp, String.append_assoc ..⟩)

theorem Fg.append {l : String} (h : Fg l) (x : String) : Fg (l ++ x) :=
  ⟨h.1.append x, h.2.append x⟩

theorem Fg.label {l : String} (h : Fg l) (j : Fin 4) :
    Fg (Tile.Construction.Frames.Frozen.label j l) :=
  h.append _

theorem Fg.of_stems {l : String} (h1 : Tile.Construction.Labels.BFNamespaceCensus.Stem l)
    (h2 : Tile.Construction.Seed.RootedNative.Stem l) : Fg l := ⟨Or.inl h1, h2⟩

theorem prefix_append_str (p r : String) : p.toList <+: (p ++ r).toList := by
  rw [String.toList_append]; exact List.prefix_append _ _

/-- A framed store label begins with its side's store head. -/
theorem storeLabel_framed_head (i : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool)
    (s t : StateName) (j : Fin 4) :
    (Tile.Construction.Take.LastClosed.storeHead i).toList <+:
      (Tile.Construction.Frames.Frozen.label j (storeLabel i p bp s t)).toList := by
  obtain ⟨R, hR⟩ := Tile.Construction.Take.LastClosed.storeLabel_head i p bp s t
  unfold Tile.Construction.Frames.Frozen.label
  rw [hR, String.append_assoc]
  exact prefix_append_str _ _

/-- A framed store label is in the BF namespace. -/
theorem storeLabel_BFNs (i : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.BFNs (Tile.Construction.Frames.Frozen.label j
        (storeLabel i p bp s t)) :=
  (Tile.Construction.Take.LastClosed.storeLabel_digit i p bp s t j).BFNs

/-- **A label that is not a store label.** -/
theorem NB.ne_store {l : String} (h : NB l) (i : Fin 4)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) (j : Fin 4) : l ≠ Tile.Construction.Frames.Frozen.label j
        (storeLabel i p bp s t) := by
  intro he
  have hb := storeLabel_BFNs i p bp s t j
  rw [← he] at hb
  rcases h with h | h | ⟨q, rest, hq, rfl⟩
  · exact h.not_BFNs hb
  · exact h.not_BFNs hb
  · have h1 := storeLabel_framed_head i p bp s t j
    rw [← he] at h1
    rcases List.prefix_or_prefix_of_prefix (prefix_append_str q rest) h1 with h' | h'
    · exact (hq i).1 h'
    · exact (hq i).2 h'

theorem FgTile.frame {t : TileType 3 (GluePort String)} (h : FgTile t) (j : Fin 4) :
    FgTile (Tile.Construction.Frames.Frozen.tile j t) := by
  intro e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hl
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (h _ a ha).label j

theorem FgTile.lift {α : Type} (f : α → String) (hf : ∀ a, Fg (f a))
    (t : TileType 3 (GluePort α)) : FgTile (GlueLift.liftTile f t) := by
  intro e l hl
  rw [GlueLift.liftTile_apply] at hl
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact hf a

/-- **A foreign tile is not a prime TAKE tile.** -/
theorem FgTile.not_takePrime {t : TileType 3 (GluePort String)} (h : FgTile t) (i : Fin 4)
    (k : Nat) : ¬ Tile.Construction.Take.Prime.TakePrime i k t := by
  rintro ⟨s, u, -, hz⟩
  exact (h _ _ hz).1.ne_store i .e true s u _ rfl

end Tile.Construction.Labels.LabelHead



end

-- source: Tile.Construction.Prefix.ChainForeign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ChainForeign

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.LabelHead

/-- A literal head separating from both namespaces is foreign. -/
theorem fg_lit {p : String} (h1 : Tile.Construction.Labels.BFNamespaceCensus.Sep p)
    (h2 : Tile.Construction.Seed.RootedNative.Sep p) :
    Fg p :=
  Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.Stem.lit h1)
      (Tile.Construction.Seed.RootedNative.Stem.lit h2)

theorem q6_labelSpell_fg (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Fg (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north g =>
    cases g <;>
      (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]) <;> ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.guidePortSpell]) <;> ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))
  | markIn p s =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))
  | markEdge p s i =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))
  | _ => (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]) <;> ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))

theorem physicalSpell_fg
    (t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    FgTile (Tile.Construction.Prefix.Spelling.physicalSpell t) := by
  intro e l h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact q6_labelSpell_fg a

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)
  (context : Tile.Construction.Prefix.Source.ReceiverContext code)

theorem q6Moves_fg (column : Fin context.original.bits.length) :
    FgMoves (context.q6Moves column) := by
  intro m hm
  rw [Tile.Construction.Prefix.Source.ReceiverContext.q6Moves] at hm
  obtain ⟨move, hmove, rfl⟩ := List.mem_map.mp hm
  apply FgTile.frame
  unfold Tile.Construction.Prefix.Source.q6SourcePiece at hmove
  rw [if_pos rfl] at hmove
  obtain ⟨qt, _, rfl⟩ := List.mem_map.mp hmove
  exact physicalSpell_fg qt.2

theorem race55_baseSpell_fg (b : Tile.Construction.Race.Race55Source.BaseLabel) :
    Fg (Tile.Construction.Race.Race55Source.baseSpell b) := by
  cases b <;>
    (dsimp only [Tile.Construction.Race.Race55Source.baseSpell,
        Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
        Tile.Construction.Labels.SourceSpell.chain]) <;>
    ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))

theorem race55_spell_fg (g : Tile.Construction.Race.Race55Source.Label) :
    Fg (Tile.Construction.Race.Race55Source.spell g) := by
  unfold Tile.Construction.Race.Race55Source.spell Tile.Construction.Labels.SourceSpell.side
      Tile.Construction.Labels.SourceSpell.suffix
  exact (race55_baseSpell_fg g.2).append _

theorem race55_gen_fg (i : Tile.Construction.Race.Race55Source.Index) :
    FgTile (Tile.Construction.Race.Race55Source.stringFamily.gen i) :=
  FgTile.lift Tile.Construction.Race.Race55Source.spell race55_spell_fg _

theorem claimTile_fg : FgTile context.claimTile :=
  (race55_gen_fg _).frame 2

theorem apexMove_fg (index : Fin 55) : FgTile (context.apexMove hcode hseed index).2 :=
  (race55_gen_fg _).frame 2

theorem sideZeroFork_fg {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  intro e l hl
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at hl
  split_ifs at hl with he
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact (h _ a ha).append _
  · exact h e l hl

theorem oldFork_fg (j : Fin 4) (p : Bool) : FgTile
    (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork
  exact (sideZeroFork_fg (FgTile.lift _ race55_baseSpell_fg _)).frame j

theorem seamFork_fg (j : Fin 4) (p : Bool) : FgTile
    (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p) := by
  intro e l hl
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork at hl
  split_ifs at hl
  · cases hl
    exact (race55_spell_fg _).label 2
  · exact oldFork_fg j p e l hl

theorem seamRepair_fg (j : Fin 4) {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.FrameZero.ApexSeamRepair.seamRepair j t) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepair
  split_ifs
  · exact seamFork_fg j true
  · exact seamFork_fg j false
  · exact h

theorem seamRepairAll_fg {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t) :=
  seamRepair_fg 0 (seamRepair_fg 1 (seamRepair_fg 3 h))

theorem reset_resetTile_fg (p : Tile.Construction.Prefix.Stitch.ResetPhase)
    (i : Fin (Tile.Construction.Prefix.Stitch.points p).length) :
    FgTile (Tile.Construction.Prefix.WorkingReset.resetTile p i) := by
  have hfirst : Fg (Tile.Construction.Prefix.WorkingReset.firstLabel p) := by
    cases p <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]) <;> ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))
  have hfinal : Fg (Tile.Construction.Prefix.WorkingReset.finalLabel p) := by
    cases p <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]) <;> ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))
  have hedge : ∀ k, Fg (Tile.Construction.Prefix.WorkingReset.edge p k) := by
    intro k
    dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
    ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))
  intro e l h
  simp only [Tile.Construction.Prefix.WorkingReset.resetTile] at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals first | exact hfirst | exact hfinal | exact hedge _

theorem reset_resetFork_fg (first : Bool) :
    FgTile (Tile.Construction.Prefix.WorkingReset.resetFork first) := by
  intro e l h
  cases first <;> simp only [Tile.Construction.Prefix.WorkingReset.resetFork, Bool.false_eq_true,
    ↓reduceIte] at h <;> split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.namespaceReset,
        Tile.Construction.Prefix.WorkingReset.resetEntry]; ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append))))

theorem reset_faces_fg (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    FgTile (Tile.Construction.Prefix.WorkingReset.faces r) := by
  rcases r with ⟨p, i⟩ | first
  · exact reset_resetTile_fg p i
  · exact reset_resetFork_fg first

theorem return_spell_fg (a : Tile.Construction.Prefix.Return.Port) :
    Fg (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab]) <;> ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))

theorem seal_spell_fg (a : Tile.Construction.Prefix.SealLN.Port) :
    Fg (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.returnExit]) <;> ((repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append)))

theorem chain_faces_fg (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    FgTile (Tile.Construction.Passes.Lift.ChainStock.faces r) := by
  rcases r with r | r | r
  · exact reset_faces_fg r
  · intro e l h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_spell_fg a
  · intro e l h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_spell_fg a

theorem renderS_fg (s : Fin 4) {u : PhysicalTile 3 String} (h : FgTile u) :
    FgTile (Tile.Construction.Prefix.ProbeTailDrivers.renderS s u) :=
  seamRepairAll_fg (h.frame _)

theorem mem_zipWith_exists {α β γ : Type} (f : α → β → γ) :
    ∀ (l₁ : List α) (l₂ : List β) (m : γ), m ∈ List.zipWith f l₁ l₂ →
      ∃ a b, b ∈ l₂ ∧ m = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l₁, b :: l₂, m, h => by
      rw [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨a, b, List.mem_cons_self, rfl⟩
      · obtain ⟨a', b', hb', rfl⟩ := mem_zipWith_exists f l₁ l₂ m h
        exact ⟨a', b', List.mem_cons_of_mem _ hb', rfl⟩

theorem pmS_fg (s : Fin 4) (x : Q6serGen.CKind × ℤ) :
    ∀ m ∈ Tile.Construction.Prefix.ProbeTailDrivers.pmS s x, FgTile m.2 := by
  intro m hm
  unfold Tile.Construction.Prefix.ProbeTailDrivers.pmS at hm
  obtain ⟨_, r, _, rfl⟩ := mem_zipWith_exists _ _ _ m hm
  exact renderS_fg s (chain_faces_fg r)

theorem routeS_fg (s : Fin 4) :
    ∀ (xs : List (Q6serGen.CKind × ℤ)), ∀ m ∈ Tile.Construction.Prefix.ProbeTailDrivers.routeS s xs,
        FgTile m.2
  | [], m, hm => by simp [Tile.Construction.Prefix.ProbeTailDrivers.routeS] at hm
  | x :: xs, m, hm => by
      rw [Tile.Construction.Prefix.ProbeTailDrivers.routeS, List.mem_append] at hm
      rcases hm with hm | hm
      · exact pmS_fg s x m hm
      · exact routeS_fg s xs m hm

theorem chainMoves_fg : FgMoves context.chainMoves := by
  intro m hm
  rw [Tile.Construction.Prefix.Source.ReceiverContext.chainMoves] at hm
  obtain ⟨move, hmove, rfl⟩ := List.mem_map.mp hm
  exact routeS_fg _ _ move hmove

end Tile.Construction.Prefix.ChainForeign



end

-- source: Tile.Construction.Probe.RetForeign
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RetForeign

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Labels.LabelHead

theorem fg_lit {p : String} (h : Lit p) : Fg p :=
  ⟨Or.inr (Or.inl ⟨p, "", h.1, by simp⟩), ⟨p, "", h.2, by simp⟩⟩

/-- The four retained prefix facts give a SEED/DRP-separating stem. -/
theorem seedStem_of_safe {k : String} (hpos : 1 ≤ k.toList.length)
    (hS : k.toList.take 1 ≠ ['S']) (hn1 : 8 ≤ k.toList.length)
    (hD : k.toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8) :
    Tile.Construction.Seed.RootedNative.Stem k := by
  refine ⟨String.ofList (k.toList.take 8), String.ofList (k.toList.drop 8), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [String.toList_ofList]
    intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · rw [h] at hpos; simp at hpos
  · rw [String.toList_ofList]
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (by
      intro h; rw [h] at hpos; simp at hpos : k.toList ≠ [])
    rw [hc] at hS ⊢
    simp only [List.take_succ_cons, List.head?_cons, ne_eq, Option.some.injEq]
    intro he
    apply hS
    simp [he]
  · rw [String.toList_ofList]
    intro h
    apply hD
    have hl : (k.toList.take 8).length = 8 := by simp; omega
    rw [List.prefix_iff_eq_take] at h
    rw [h, hl]
  · rw [String.toList_ofList]
    intro h
    have h1 := h.length_le
    rw [List.length_take] at h1
    have h2 : Tile.Construction.Seed.RootedNative.drpStem.length = 11 := by decide
    have h3 : min 8 k.toList.length ≤ 8 := Nat.min_le_left _ _
    omega
  · apply String.toList_injective
    simp [String.toList_append]

theorem fg_baseSpell (b : Tile.Construction.Race.Race55Source.BaseLabel) :
    Fg (Tile.Construction.Race.Race55Source.baseSpell b) := by
  rcases Tile.Construction.Seed.RootedNative.race55_base_prefix b with ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ |
      ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ <;> (rw [h]; exact (fg_lit (by decide)).append r)

theorem fg_race55Spell (g : Tile.Construction.Race.Race55Source.Label) :
    Fg (Tile.Construction.Race.Race55Source.spell g) := by
  unfold Tile.Construction.Race.Race55Source.spell Tile.Construction.Labels.SourceSpell.side
      Tile.Construction.Labels.SourceSpell.suffix
  exact (fg_baseSpell _).append _

theorem fgTile_race55 (i : Tile.Construction.Race.Race55Source.stringFamily.Index) :
    FgTile (Tile.Construction.Race.Race55Source.stringFamily.gen i) :=
  FgTile.lift _ fg_race55Spell (Tile.Construction.Race.Race55Source.typedFamily.gen i)

theorem fg_strip (k : Fin 290) :
    Fg (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)) := by
  refine ⟨Or.inr (Or.inl ⟨_, "", (Tile.Construction.Return.DescriptorFacts.retCodebookBF k).2, by
      simp⟩), ?_⟩
  obtain ⟨hpos, hS, hn1, hD⟩ := Tile.Construction.Seed.RootedNative.stripDriver_prefix_safe k
  exact seedStem_of_safe hpos hS hn1 hD

theorem fg_repairName (k : Fin 290) : Fg (Tile.Construction.Return.SourceDecomposition.repairName
    k) :=
  (fg_strip k).append "#side0"

theorem fg_sideLabel_repair (s : Fin 4) (k : Fin 290) :
    Fg (Tile.Construction.Return.Side.sideLabel s
        (Tile.Construction.Return.SourceDecomposition.repairName k)) := by
  obtain ⟨tail', htail'⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) "#side0" "#side0"
      ("#side" ++ toString s.val) (by decide)
          (Tile.Construction.Seed.RootedNative.stripDriver_no_hash k)
  unfold Tile.Construction.Return.Side.sideLabel
  rw [show Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" from rfl, htail']
  exact (fg_strip k).append _

theorem fgTile_fN (frame s : Fin 4) (t : Tile.Construction.Return.Generated.PhysicalTile) :
    FgTile (Tile.Construction.Return.RetNativeJ.fN frame s t) := by
  unfold Tile.Construction.Return.RetNativeJ.fN
  apply FgTile.frame
  unfold Tile.Construction.Return.RetNativeJ.sideImg
  split_ifs with hs
  · exact FgTile.lift _ fg_repairName t
  · intro e l h
    unfold Tile.Construction.Return.Side.sideTile at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [GlueLift.liftTile_apply] at ha
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact fg_sideLabel_repair s k

theorem fgTile_fS (frame s : Fin 4) (t : Tile.Construction.Return.Generated.PhysicalTile) :
    FgTile (Tile.Construction.Return.RetResidue.fS frame s t) := by
  unfold Tile.Construction.Return.RetResidue.fS
  split
  · split_ifs
    · exact (fgTile_race55 _).frame frame
    · exact fgTile_fN frame s t
  · split_ifs
    · exact (fgTile_race55 _).frame frame
    · exact fgTile_fN frame s t

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)
  (context : Tile.Construction.Prefix.Source.ReceiverContext code)

theorem retMoves_fg : FgMoves (context.retMoves hcode hseed) := by
  unfold Tile.Construction.Prefix.Source.ReceiverContext.retMoves
      Tile.Construction.Return.RetNativeJ.schedR
  intro m hm
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
  dsimp only [Tile.Construction.Passes.Choice.mapMoveR]
  exact fgTile_fS 2 context.side x.2

theorem fg_portName (s : Fin 4) (p : Tile.Construction.Labels.CDprime.Port) :
    Fg (Tile.Construction.Return.CdCoherence.portName s p) := by
  cases p with
  | konn | dEntry | dCont | dStop | dGate =>
      exact (fg_lit (by decide)).append _
  | cEdge i | contEdge i =>
      exact (((fg_lit (by decide)).append _).append _).append _

theorem fgTile_spellCD (frame s : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Labels.CDprime.Port) :
    FgTile (Tile.Construction.Return.CdCoherence.spellCD frame s t) := by
  unfold Tile.Construction.Return.CdCoherence.spellCD
  apply FgTile.frame
  intro e l h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fg_portName s a

/-- `c43-r1-BF<d>:north[north17[base,l` separates from every store head. -/
theorem storeSep_bfLow (d : Nat) (hd : d < 4) :
    StoreSep ("c43-r1-BF" ++ toString d ++ ":north[north17[base,l") := by
  intro i
  unfold Tile.Construction.Take.LastClosed.storeHead
  interval_cases d <;> fin_cases i <;> decide

theorem fg_bfLaunch (j : Fin 4) : Fg (Tile.Construction.Frames.FrozenBgate.bfLaunch j) := by
  have hd : Tile.Construction.Frames.FrozenBgate.bfIndex j < 4 := Nat.mod_lt _ (by decide)
  have he : Tile.Construction.Frames.FrozenBgate.bfLaunch j =
      ("c43-r1-BF" ++ toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          ":north[north17[base,l") ++
        "o[e,e:kH.sel,3]]]" := by
    unfold Tile.Construction.Frames.FrozenBgate.bfLaunch
    simp only [String.append_assoc]
    rfl
  refine ⟨Or.inr (Or.inr ⟨_, _, storeSep_bfLow _ hd, he⟩), ?_⟩
  unfold Tile.Construction.Frames.FrozenBgate.bfLaunch
  simp only [String.append_assoc]
  exact ⟨"c43-r1-BF", _, by decide, rfl⟩

theorem fgTile_gateKey (s outer : Fin 4) : FgTile (Tile.Construction.Frames.FrozenBgateSides.key s
    outer) := by
  intro e l h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  split_ifs at h with he
  · have hl := (Option.some.inj h).symm
    subst hl
    unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
    apply Fg.label
    ((repeat (first | apply Fg.append | exact fg_lit (by decide))))
  · rcases Tile.Construction.Labels.LabelOwnershipR1Gates.frameKey_sound _ e l h with rfl | rfl
    · apply Fg.label; ((repeat (first | apply Fg.append | exact fg_lit (by decide))))
    · exact (fg_bfLaunch _).label _

theorem fgTile_nativeCd (s : Fin 4) (t : PhysicalTile 3 Tile.Construction.Labels.CDprime.Port) :
    FgTile (Tile.Construction.Native.BoardS.nativeCd s t) := by
  unfold Tile.Construction.Native.BoardS.nativeCd Tile.Construction.Native.BoardS.fCS'
      Tile.Construction.Family.GateFibre3.fCS
  split_ifs
  · exact fgTile_fS 2 s _
  · exact fgTile_gateKey s 2
  · unfold Tile.Construction.Native.BoardS.konnPatch
    split_ifs
    · exact fgTile_fS 2 s _
    · exact fgTile_spellCD 2 s t

theorem cdMoves_fg : FgMoves (context.cdMoves hcode hseed) := by
  unfold Tile.Construction.Prefix.Source.ReceiverContext.cdMoves
      Tile.Construction.Return.CdNativeJ.cdFullJ Tile.Construction.Return.CdNativeJ.cdSchedJ
    Tile.Construction.Return.CdNativeJ.routeJ Tile.Construction.Return.CdNativeJ.gateJ
  intro m hm
  simp only [List.map_append, List.map_map, List.mem_append, List.mem_map,
    List.mem_singleton, Function.comp_apply] at hm
  rcases hm with ⟨x, _, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact fgTile_nativeCd context.side _
  · dsimp only [Tile.Construction.Return.CdNativeJ.mapM]
    exact fgTile_nativeCd context.side _

theorem fgTile_sideZeroFork {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  intro e l hl
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at hl
  split_ifs at hl with he
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact (h _ a ha).append _
  · exact h e l hl

theorem fgTile_oldFork (j : Fin 4) (p : Bool) : FgTile
    (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) :=
  (fgTile_sideZeroFork (FgTile.lift _ fg_baseSpell _)).frame j

theorem fgTile_seamFork (j : Fin 4) (p : Bool) : FgTile
    (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p) := by
  intro e l hl
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork at hl
  split_ifs at hl
  · have := (Option.some.inj hl).symm
    subst this
    exact (fg_race55Spell _).label 2
  · exact fgTile_oldFork j p e l hl

theorem fgTile_seamRepair (j : Fin 4) {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.FrameZero.ApexSeamRepair.seamRepair j t) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepair
  split_ifs
  · exact fgTile_seamFork j true
  · exact fgTile_seamFork j false
  · exact h

theorem fgTile_renderS (s : Fin 4) {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.Prefix.ProbeTailDrivers.renderS s t) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.renderS
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
  exact fgTile_seamRepair 0 (fgTile_seamRepair 1 (fgTile_seamRepair 3 (h.frame _)))

theorem fg_probeLabel (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Fg (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
            Tile.Construction.Prefix.ProbeReader.northPortSpell,
          Tile.Construction.Prefix.ProbeReader.northBase]; ((repeat (first | apply Fg.append | exact fg_lit (by decide)))))
  | guide p s port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
            Tile.Construction.Prefix.ProbeReader.guidePortSpell];
          ((repeat (first | apply Fg.append | exact fg_lit (by decide)))))
  | resetStart p key =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]; ((repeat (first | apply Fg.append | exact fg_lit (by decide))))

theorem fgTile_stationTileS (s : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Prefix.ProbeReader.Label) :
    FgTile (Tile.Construction.Prefix.ProbeTailDrivers.stationTileS s t) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.stationTileS
  apply fgTile_renderS
  have hp : FgTile (Tile.Construction.Prefix.ProbeReader.physicalSpell t) := by
    intro e l h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact fg_probeLabel a
  unfold Tile.Construction.FrameZero.Probe.repair
  split_ifs
  · exact fgTile_sideZeroFork hp
  · exact hp

/-- A pass places only (translated) template tiles. -/
theorem passSchedule_tiles {S : System 3 String}
    (D : Tile.Construction.Passes.Driver.Driver 3 String) (P : PhysicalTile 3 String → Prop)
    (h : ∀ s b, ∀ m ∈ D.template s b, P m.2) :
    ∀ (q : D.State) (w : List Bool), ∀ pl ∈ D.passSchedule S q w, P pl.tile := by
  intro q w
  induction w generalizing q with
  | nil => intro pl hpl; simp [Tile.Construction.Passes.Driver.Driver.passSchedule] at hpl
  | cons b w ih =>
      intro pl hpl
      rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.mem_append] at hpl
      rcases hpl with hpl | hpl
      · unfold Tile.Construction.Passes.Driver.Driver.stationSchedule
          Tile.Construction.Passes.Driver.Driver.placed at hpl
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hpl
        obtain ⟨m, hm, rfl⟩ := hpl
        exact h q b m hm
      · exact ih _ pl hpl

theorem probeMoves_fg (row : Fin (context.height+1)) :
    FgMoves (context.probeMoves hcode hseed row) := by
  unfold Tile.Construction.Prefix.Source.ReceiverContext.probeMoves
  intro m hm
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hm
  refine passSchedule_tiles (S := Tile.Construction.Tower.History.simulator code hcode hseed) _
      FgTile ?_ _ _ pl hpl
  intro s b m hm
  unfold Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS
      Tile.Construction.Passes.Driver.Driver.offset at hm
  simp only [List.mem_map] at hm
  obtain ⟨m0, hm0, rfl⟩ := hm
  unfold Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS at hm0
  simp only [List.mem_map] at hm0
  obtain ⟨m1, _, rfl⟩ := hm0
  exact fgTile_stationTileS _ _

theorem fg_resetSpell (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Fg (Tile.Construction.Prefix.ProbeResetLN.spell p) := by
  cases p with
  | launch p => exact fg_probeLabel (.north (.lo (!p) .head 3))
  | edge p ph i =>
      cases ph <;>
        (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
            Tile.Construction.Prefix.ProbeResetLN.phaseStem]; ((repeat (first | apply Fg.append | exact fg_lit (by decide)))))
  | _ => dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; ((repeat (first | apply Fg.append | exact fg_lit (by decide))))

theorem fgTile_resetFaces (r : Tile.Construction.Prefix.ProbeResetLN.Role) :
    FgTile (Tile.Construction.Prefix.ProbeResetLN.faces r) := by
  intro e l h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fg_resetSpell a

theorem resetMoves_fg (row : Fin context.height) :
    FgMoves (context.resetMoves hcode hseed row) := by
  unfold Tile.Construction.Prefix.Source.ReceiverContext.resetMoves
      Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS
    Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS
  intro m hm
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hm
  obtain ⟨pl, hpl, rfl⟩ := hm
  rw [List.mem_append, List.mem_append] at hpl
  rcases hpl with (hpl | hpl) | hpl
  · unfold Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS at hpl
    simp only [List.map_map, List.mem_map, List.map_append, List.mem_append,
      List.mem_singleton, Function.comp_apply] at hpl
    rcases hpl with ⟨i, _, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact fgTile_renderS _ (fgTile_resetFaces _)
    · exact fgTile_renderS _ (fgTile_resetFaces _)
  · refine passSchedule_tiles (S := Tile.Construction.Tower.History.simulator code hcode hseed) _
      FgTile ?_ _ _ pl
      hpl
    intro q b x hx
    unfold Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
        Tile.Construction.Passes.Driver.Driver.offset at hx
    simp only [List.mem_map] at hx
    obtain ⟨x0, hx0, rfl⟩ := hx
    unfold Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS
        Tile.Construction.Prefix.ProbeTailDrivers.colS at hx0
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx0
    apply fgTile_renderS
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · split at hy <;> (obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact fgTile_resetFaces _)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact fgTile_resetFaces _
    · exact fgTile_resetFaces _
  · unfold Tile.Construction.Prefix.ProbeTailDrivers.headMovesS at hpl
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hpl
    obtain ⟨i, _, rfl⟩ := hpl
    exact fgTile_renderS _ (fgTile_resetFaces _)

end Tile.Construction.Probe.RetForeign



end

-- source: Tile.Construction.Passes.Cbp.TakeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead

theorem FgTile.nsTile {t : TileType 3 (GluePort String)} (h : FgTile t) : NSTile t :=
  fun e l hl => (h e l hl).2

end Tile.Construction.Passes.Cbp.TakeExclusion



end

-- source: Tile.Construction.Take.Classification
section

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead Tile.Construction.Passes.Cbp.TakeExclusion

theorem excl_of_fg {t : TileType 3 (GluePort String)} (h : FgTile t) : Excl t :=
  ⟨Tile.Construction.Passes.Cbp.TakeExclusion.FgTile.nsTile h,
      Tile.Construction.Labels.LabelHead.FgTile.not_takePrime h⟩

theorem fgMoves_excl {xs : List StringMove} (h : FgMoves xs) {m : StringMove} (hm : m ∈ xs) :
    Excl m.2 := excl_of_fg (h m hm)

theorem receiver_excl_proof {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (hseed : code.seed.length = 1) (context : ReceiverContext code)
    (role : ReceiverRole hcode hseed context) : Excl role.move.2 := by
  cases role with
  | q6 column index =>
      exact fgMoves_excl (Tile.Construction.Prefix.ChainForeign.q6Moves_fg (context := context)
          column)
        (List.get_mem _ _)
  | chain index =>
      exact fgMoves_excl (Tile.Construction.Prefix.ChainForeign.chainMoves_fg (context := context))
        (List.get_mem _ _)
  | probe row index =>
      exact fgMoves_excl (Tile.Construction.Probe.RetForeign.probeMoves_fg hcode hseed context row)
        (List.get_mem _ _)
  | reset row index =>
      exact fgMoves_excl (Tile.Construction.Probe.RetForeign.resetMoves_fg hcode hseed context row)
        (List.get_mem _ _)
  | apex index => exact excl_of_fg (Tile.Construction.Prefix.ChainForeign.apexMove_fg hcode hseed
      context index)
  | claim => exact excl_of_fg (Tile.Construction.Prefix.ChainForeign.claimTile_fg
      (context := context))
  | ret index =>
      exact fgMoves_excl (Tile.Construction.Probe.RetForeign.retMoves_fg hcode hseed context)
        (List.get_mem _ _)
  | cd index =>
      exact fgMoves_excl (Tile.Construction.Probe.RetForeign.cdMoves_fg hcode hseed context)
        (List.get_mem _ _)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Classification



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Take in
open Tile.Construction.Take.Classification in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Platform.StaticContracts in
open Tile.Construction.Labels.LabelHead in
open Tile.Construction.Passes.Cbp.TakeExclusion in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (hseed : code.seed.length = 1) (context : ReceiverContext code)
    (role : ReceiverRole hcode hseed context),
    Excl role.move.2 :=
  @Tile.Construction.Take.Classification.receiver_excl_proof
end
