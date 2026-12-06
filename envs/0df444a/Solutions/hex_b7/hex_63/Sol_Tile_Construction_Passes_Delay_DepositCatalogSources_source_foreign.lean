-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.DepositCatalogSources.source_foreign
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:58:02.609872+00:00
-- url     : https://prove2.me/submissions/3a829918-3cc7-47c2-8d17-b1e953d6436e

import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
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

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem family_gen_zero (F : Tile.Construction.Family.Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Tile.Construction.Family.Family.map]

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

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

/-- **Prefix kept.** No match starts in `p`, so every replacement keeps `p`. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
    rw [he, String.toByteArray_append]
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < p.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s p 0 hn _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key, Nat.zero_add,
      getElem?_pos (p.toByteArray ++ tail.toByteArray) i (by rw [ByteArray.size_append]; omega),
      getElem?_pos p.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨rest, hr⟩ := keep_from pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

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

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

/-- A landing reader emits only its source input and output ports. -/
theorem sound : family.FaceLabelsIn allows := by
  intro i e l h
  change (reader (parity i) false e).map labelSpell = some l at h
  rw [reader_eq_raw] at h
  simp only [rawTile] at h
  split_ifs at h with hz hx
  · exact ⟨parity i, Or.inr ⟨hz, (Option.some.inj h).symm⟩⟩
  · exact ⟨parity i, Or.inl ⟨hx, (Option.some.inj h).symm⟩⟩
  · cases h

/-- The even literal key is the restored direct-even HEAD reader. -/
theorem even_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[0] = family.gen (0 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The odd literal key is the native odd HEAD reader. -/
theorem odd_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[1] = family.gen (1 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- Reindex each of the two installed keys by its semantic reader role.
This is a two-constructor unfolding, not a stock or codebook certificate. -/
theorem installed_reindex (i : Tile.Construction.Family.FamiliesSmall.q6dFamily.Index) :
    ∃ r : Fin 2, Tile.Construction.Family.FamiliesSmall.q6dFamily.gen i = family.gen r := by
  have hi := i.property
  change i.val ∈ Tile.Construction.Family.FamiliesSmall.q6dKeys.toFinset at hi
  simp only [List.mem_toFinset, Tile.Construction.Family.FamiliesSmall.q6dKeys, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi
  · exact ⟨0, hi.trans even_key⟩
  · exact ⟨1, hi.trans odd_key⟩

/-- The installed base inherits its contract from the semantic reader family. -/
theorem installed_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn allows := by
  intro i e l h
  obtain ⟨r, hr⟩ := installed_reindex i
  rw [hr] at h
  exact sound r e l h

end Tile.Construction.Prefix.Decrement



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Tile.Construction.Prefix.State.State) :
    ∃ r, Tile.Construction.Prefix.State.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Tile.Construction.Prefix.State.sourceName
      s).toList := by
    cases s <;>
      simp only [Tile.Construction.Prefix.State.sourceName, ← String.append_assoc,
          String.reduceAppend] <;>
      repeat (first
        | (decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Tile.Construction.Prefix.State.sourceName s
        = String.ofList (Tile.Construction.Prefix.State.sourceName s).toList :=
            (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement

open Tile.ATAM Tile.Geometry

/-- Transport a frame-zero grammar through the source's physical rotation and
label suffix. The source grammar is stated on generator faces, independently
of stock and fibres. -/
theorem framed_sound (F : Tile.Construction.Family.Family String)
    (P : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j F).FaceLabelsIn
      (fun e l => ∃ s,
        P ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            j.val)).symm e) s ∧
        l = Tile.Construction.Frames.Frozen.label j s) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (F.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : F.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, hF i _ s hs, hl.symm⟩

/-- The installed landing pair inherits its grammar by reindexing the two
literal keys to the native odd and restored direct-even HEAD readers. -/
theorem q6dSource_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn
    q6dSourceAllows := by
  exact Tile.Construction.Prefix.Decrement.installed_sound

/-- One proof covers the Q6D source and all of its physical frame images. -/
theorem q6d_sound (j : Fin 4) :
    (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
      else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j) := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    have h0 := framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily
      q6dSourceAllows q6dSource_sound (0 : Fin 4)
    intro i e l h
    apply h0 i e l
    simpa [Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simp only [hj, if_false]
    change
        (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.Family.FamiliesSmall.q6dFamily).FaceLabelsIn (q6dAllows j)
    intro i e l h
    exact framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily q6dSourceAllows
        q6dSource_sound j i e l h

/-- Exact registry target: every installed Q6D frame has the semantic
even/odd HEAD landing labels on the rotated source faces. -/
theorem q6d_installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).FaceLabelsIn
        (q6dAllows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j)
  exact q6d_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Seed
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Seed

open Tile.ATAM Tile.Geometry

/-- The normalized diagnostic generator has exactly the three source roles
admitted by `allows`. -/
theorem base_sound : Tile.Construction.Family.Seed.seedFamily.FaceLabelsIn allows := by
  intro i e l h
  unfold Tile.Construction.Family.Seed.seedFamily at i h
  change GlueLift.liftTile Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.rawFamily.gen i) e = some l at h
  rcases i with ⟨parent, mask⟩ | ⟨parent, mask, tag⟩ | mask
  · exact Or.inl ⟨parent, mask, h⟩
  · exact Or.inr (Or.inl ⟨parent, mask, tag, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mask, h⟩))

/-- Each appended TDN root is generated by `rootAtLaunch`, and its face
labels satisfy the fourth source clause. -/
theorem tdn_sound : Tile.Construction.Family.SeedFrozenRoots.tdnRoots.FaceLabelsIn allows := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.SeedFrozenRoots.tdnRoot (0 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.tdnRoot (1 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.oddRoot (0 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.oddRoot (1 : Fin 2) := by
    have hm := i.property
    change i.val ∈ [Tile.Construction.Family.SeedFrozenRoots.tdnRoot (0 : Fin 2),
      Tile.Construction.Family.SeedFrozenRoots.tdnRoot (1 : Fin 2),
          Tile.Construction.Family.SeedFrozenRoots.oddRoot (0 : Fin 2),
      Tile.Construction.Family.SeedFrozenRoots.oddRoot (1 : Fin 2)].toFinset at hm
    simpa only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] using hm
  change i.val e = some l at h
  rcases hi with hi | hi | hi | hi
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by simpa [hi] using h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by simpa [hi] using h⟩)))

  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by simpa [hi] using h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by simpa [hi] using h⟩)))

/-- The installed inventory's SEED entry is the union of the structural
diagnostic family and the four structural TDN roots. -/
theorem installed_sound :
    (Tile.Construction.Labels.Inventory.r5Inventory.family .seed).FaceLabelsIn allows := by
  change Tile.Construction.Family.SeedFrozenRoots.seedFamily.FaceLabelsIn allows
  intro i e l h
  change (Tile.Construction.Family.Seed.seedFamily.union
      Tile.Construction.Family.SeedFrozenRoots.tdnRoots).gen i e = some l at h
  cases i with
  | inl i => exact base_sound i e l h
  | inr i => exact tdn_sound i e l h

end Tile.Construction.Labels.LabelOwnershipR1Seed



end

-- source: Tile.Construction.Labels.LabelOwnershipR1DRP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1DRP

open Tile.ATAM Tile.Geometry

/-- Every generator of the D1 base family is a retained source role or its
single repaired head. This bridges the constructor sum to the source grammar. -/
theorem base_sound : Tile.Construction.Labels.DRPString.base.FaceLabelsIn sourceAllows := by
  intro i e s hs
  rcases i with ⟨r, hr⟩ | h
  · change Tile.Construction.Labels.DRPString.rawGen r e = some s at hs
    exact Or.inl ⟨r, hr, hs⟩
  · have hh : h.val = Tile.Construction.Labels.DRPString.repairedHead := by
      have hm := h.property
      change h.val ∈ ([Tile.Construction.Labels.DRPString.repairedHead] :
        List (Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String)).toFinset at hm
      simpa only [List.mem_toFinset, List.mem_singleton] using hm
    change h.val e = some s at hs
    exact Or.inr (hh ▸ hs)

end Tile.Construction.Labels.LabelOwnershipR1DRP



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem query_namespace (q : Query) :
    (querySpell q).toList[7]? = some 'r' ∨
      (querySpell q).toList[7]? = some 'e' := by
  cases q with
  | reset μ p t =>
    apply Or.inl
    dsimp only [querySpell,Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
    repeat (apply char_append)
    decide
  | tail μ p k =>
    apply Or.inl
    dsimp only [querySpell,Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat (apply char_append)
    decide
  | excursion μ p ph b f z n =>
    apply Or.inr
    dsimp only [querySpell,Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat (apply char_append)
    decide

theorem gate_namespace (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

theorem separated_namespace (s : String) (c : Char)
    (hs : s.toList[7]? = some c)
    (hr : c ≠ 'r') (he : c ≠ 'e') (hn : c ≠ 'n') : Separated s := by
  constructor
  · intro q j k h
    have hsource := frame_char s k 7 c hs
    have hquery := query_namespace q
    rw [framedQuery,render_eq_frame] at h
    rcases hquery with hq | hq
    · have hq' := frame_char _ j 7 'r' hq
      rw [h,hsource] at hq'
      exact hr (Option.some.inj hq')
    · have hq' := frame_char _ j 7 'e' hq
      rw [h,hsource] at hq'
      exact he (Option.some.inj hq')
  · intro μ p j k h
    rw [render_eq_frame] at h
    have hq := frame_char _ j 7 'n' (gate_namespace μ p)
    rw [h,frame_char s k 7 c hs] at hq
    exact hn (Option.some.inj hq)

theorem foreign_frozen (F : Tile.Construction.Family.Family String)
    (hF : F.FaceLabelsIn (fun _ s => Separated s)) (k : Fin 4) :
    Foreign (Tile.Construction.Frames.Frozen.family k F) := by
  have hfaces : (Tile.Construction.Frames.Frozen.family k F).FaceLabelsIn
      (fun _ s => ∃ a, Separated a ∧ Tile.Construction.Labels.SourceSpell.frame a k = s) := by
    intro i e s h
    change (F.gen i _).map (Tile.Construction.Frames.Frozen.label k) = some s at h
    obtain ⟨a,ha,hs⟩ := Option.map_eq_some_iff.mp h
    exact ⟨a,hF i _ a ha,hs⟩
  constructor
  · intro q j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hfaces
    rintro ⟨a,ha,h⟩
    exact ha.1 q j k h.symm
  · intro μ p j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hfaces
    rintro ⟨a,ha,h⟩
    exact ha.2 μ p j k h.symm

theorem foreign_zero (F : Tile.Construction.Family.Family String)
    (hF : F.FaceLabelsIn (fun _ s => Separated s)) : Foreign F := by
  constructor
  · intro q j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    intro hs
    apply hs.1 q j 0
    simp [Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix]
  · intro μ p j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    intro hs
    apply hs.2 μ p j 0
    simp [Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix]

theorem foreign_framed (F : Tile.Construction.Family.Family String)
    (hF : F.FaceLabelsIn (fun _ s => ∃ a k, Separated a ∧
        Tile.Construction.Labels.SourceSpell.frame a k = s)) :
    Foreign F := by
  constructor
  · intro q j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.1 q j k h.symm
  · intro μ p j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.2 μ p j k h.symm

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

theorem faceHead_union {F G : Tile.Construction.Family.Family String} (hF : FaceHead F)
    (hG : FaceHead G) :
    FaceHead (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

section Drop

open Tile.Construction.Prefix.DropSource

theorem portLabel_head : Head Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.portLabel]
  ((
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

end Drop

/-- Q6 north LO states begin with Q6SER, including both parities. -/
theorem q6_north_head (port : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    Head (Tile.Construction.Prefix.Spelling.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase,
      Tile.Construction.Prefix.Spelling.stateSpell, Tile.Construction.Prefix.Spelling.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> ((
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The complete Q6 typed spelling grammar, before framing. -/
theorem q6_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.guidePortSpell] <;> ((
                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.paritySpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> ((
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ => dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; ((
                                                                        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The shared grammar includes every reset token, not only its reachable
live cases; INVALID spellings remain explicit in the upstream parser. -/
theorem query_stem (q : Query) : QueryStem (querySpell q) := by
  cases q with
  | reset μ p t =>
    cases t with
    | live k => exact live_reset_query μ p k
    | dormant s => exact dormant_reset_query μ p s
  | tail μ p k => exact tail_query μ p k
  | excursion μ p ph b f z n => exact excursion_query μ p ph b f z n

theorem query_rendered_stem (q : Query) (j : Fin 4) : QueryStem (framedQuery q j) := by
  have h := query_stem q
  unfold framedQuery Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem gate_rendered_stem (μ : Mode) (p : Parity) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  have h := gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem head_separated (s : String) (hs : Head s) : Separated s := by
  constructor
  · intro q j k
    exact Ne.symm ((hs.frame k).ne_query (query_rendered_stem q j))
  · intro μ p j k
    exact Ne.symm ((hs.frame k).ne_query (gate_rendered_stem μ p j))

theorem foreign_head (F : Tile.Construction.Family.Family String) (hF : FaceHead F) : Foreign F :=
  foreign_zero F (fun i e s h => head_separated s (hF i e s h))

theorem q6d_foreign (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d k)) := by
  apply foreign_framed
  intro i e s h
  obtain ⟨a,ha,hs⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound k
      i e s h
  obtain ⟨p,hp⟩ := ha
  rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact ⟨_,k,head_separated _ (q6_label_head _),hs.symm⟩
  · exact ⟨_,k,head_separated _ (q6_label_head _),hs.symm⟩

theorem stitch_namespace_head (s : String) :
    Head (Tile.Construction.Prefix.Stitch.namespaceReset s) := by
  dsimp only [Tile.Construction.Prefix.Stitch.namespaceReset]
  (open Tile.Checker.TreeStock in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem stitch_first_head (p : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.Stitch.firstLabel p) := by
  cases p <;> dsimp only [Tile.Construction.Prefix.Stitch.firstLabel,
    Tile.Construction.Prefix.Stitch.resetEntry,
        Tile.Construction.Prefix.Stitch.namespaceReset] <;> (open Tile.Checker.TreeStock in (
                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

theorem stitch_final_head (p : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.Stitch.finalLabel p) := by
  cases p <;> dsimp only [Tile.Construction.Prefix.Stitch.finalLabel,
    Tile.Construction.Prefix.Stitch.returnEntry,
        Tile.Construction.Prefix.Stitch.namespaceReset] <;> (open Tile.Checker.TreeStock in (
                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

theorem stitch_edge_head (p : Tile.Construction.Prefix.Stitch.ResetPhase) (n : Nat) :
    Head (Tile.Construction.Prefix.Stitch.edge p n) := by
  dsimp only [Tile.Construction.Prefix.Stitch.edge,Tile.Construction.Prefix.Stitch.namespaceReset]
  (open Tile.Checker.TreeStock in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem return_even_head (p : Tile.Construction.Prefix.Return.Port) :
    Head (Tile.Construction.Prefix.Return.spellEven p) := by
  cases p <;> dsimp only [Tile.Construction.Prefix.Return.spellEven] <;> (open Tile.Checker.TreeStock in (
                                                                             (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                ← String.append_assoc, String.reduceAppend]
                                                                                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                      (by decide +kernel))) | apply PrefixHead.append)))))))

theorem stitch_role_head (r : Tile.Construction.Prefix.Stitch.StitchRole) (e : Direction 3)
    (s : String) (h : Tile.Construction.Prefix.Stitch.faces r e = some s) : Head s := by
  cases r with
  | workingReset p i =>
    simp only [Tile.Construction.Prefix.Stitch.faces,Tile.Construction.Prefix.Stitch.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact stitch_first_head _
      | with_reducible exact stitch_final_head _
      | with_reducible exact stitch_edge_head _ _
  | resetFork b =>
    cases b <;> simp only [Tile.Construction.Prefix.Stitch.faces,
        Tile.Construction.Prefix.Stitch.resetFork,
      Bool.false_eq_true,↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact stitch_first_head _
      | with_reducible exact stitch_namespace_head _
  | periodicReturn r =>
    obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_even_head p
  | capReentry =>
    simp only [Tile.Construction.Prefix.Stitch.faces,Tile.Construction.Prefix.Stitch.capReentry]
        at h
    split_ifs at h <;> cases h
    · dsimp only [Tile.Construction.Prefix.Stitch.returnExit]
      (open Tile.Checker.TreeStock in (
          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                             ← String.append_assoc, String.reduceAppend]
                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
    · (open Tile.Checker.TreeStock in (
          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                             ← String.append_assoc, String.reduceAppend]
                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                   (by decide +kernel))) | apply PrefixHead.append)))))))

theorem stitch_source_head : FaceHead Tile.Construction.Prefix.Stitch.family := by
  intro i e s h
  obtain ⟨r,hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some s at h
  rw [← hr] at h
  exact stitch_role_head r e s h

theorem stitch_foreign (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch k)) := by
  change Foreign (if k.val = 0 then Tile.Construction.Prefix.Stitch.family else
    Tile.Construction.Frames.FrozenFamilies.frame .q6estitch k)
  split_ifs
  · exact foreign_head _ stitch_source_head
  · exact foreign_frozen _ (fun i e s h => head_separated s (stitch_source_head i e s h)) k

theorem seed_bond_head (n : Nat) : Head ("SEED:" ++
    Tile.Construction.Family.Seed.directionName n) := by
  (open Tile.Checker.TreeStock in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem seed_launch_head (tail : String) : Head (Tile.Construction.Family.Seed.launch ++ tail) := by
  dsimp only [Tile.Construction.Family.Seed.launch]
  (open Tile.Checker.TreeStock in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem seed_normalize_head (s : String) (h : Head s) :
    Head (Tile.Construction.Family.Seed.normalize s) := by
  unfold Tile.Construction.Family.Seed.normalize
  split_ifs
  · simpa only [String.append_empty] using seed_launch_head ""
  · exact seed_launch_head _
  · exact seed_launch_head _
  · exact seed_launch_head _
  · exact h

theorem seed_tile_face {f : Fin 6 → Option String} (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.Seed.tile f e = some s) : ∃ k, f k = some s := by
  unfold Tile.Construction.Family.Seed.tile at h
  split_ifs at h <;> exact ⟨_,h⟩

theorem seed_node_head (p : Fin 6) (m : Fin 32) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.Seed.node p m e = some s) : Head s := by
  obtain ⟨k,hk⟩ := seed_tile_face e s h
  split_ifs at hk <;> simp only [Tile.Construction.Family.Seed.bond,Option.some.injEq] at hk
  all_goals subst hk
  all_goals exact seed_bond_head _

theorem seed_root_head (p : Fin 5) (m : Fin 16) (tag : Fin 5)
    (e : Direction 3) (s : String) (h : Tile.Construction.Family.Seed.root p m tag e = some s) :
        Head s := by
  obtain ⟨k,hk⟩ := seed_tile_face e s h
  split_ifs at hk <;> simp only [Tile.Construction.Family.Seed.bond,Option.some.injEq] at hk
  all_goals subst hk
  all_goals first | exact seed_bond_head _ | exact seed_launch_head _

theorem seed_centre_head (m : Fin 63) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.Seed.centre m e = some s) : Head s := by
  obtain ⟨k,hk⟩ := seed_tile_face e s h
  split_ifs at hk
  simp only [Tile.Construction.Family.Seed.bond,Option.some.injEq] at hk
  all_goals subst hk
  all_goals exact seed_bond_head _

theorem seed_tdn_launch_head (tail : String) : Head
    (Tile.Construction.Family.SeedFrozenRoots.tdnLaunch ++ tail) := by
  dsimp only [Tile.Construction.Family.SeedFrozenRoots.tdnLaunch]
  (open Tile.Checker.TreeStock in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem seed_rootAtLaunch_head (p : Fin 5) (m : Fin 16) (launch : String)
    (hl : Head launch) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m launch e = some s) : Head s := by
  obtain ⟨k,hk⟩ := seed_tile_face e s h
  split_ifs at hk <;> simp only [Tile.Construction.Family.Seed.bond,Option.some.injEq] at hk
  all_goals subst hk
  all_goals first | exact hl | exact seed_bond_head _

theorem seed_tdn_head (i : Fin 2) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SeedFrozenRoots.tdnRoot i e = some s) : Head s := by
  unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
  split_ifs at h
  · exact seed_rootAtLaunch_head _ _ _
      (by simpa only [String.append_empty] using seed_tdn_launch_head "") e s h
  · exact seed_rootAtLaunch_head _ _ _ (seed_tdn_launch_head _) e s h

theorem seed_odd_head (i : Fin 2) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SeedFrozenRoots.oddRoot i e = some s) : Head s := by
  unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
  split_ifs at h <;> exact seed_rootAtLaunch_head _ _ _ (seed_tdn_launch_head _) e s h

theorem seed_source_head :
    FaceHead (Tile.Construction.Labels.Inventory.r5Inventory.family .seed) := by
  intro i e s h
  rcases Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e s h with
    ⟨p,m,h⟩ | ⟨p,m,t,h⟩ | ⟨m,h⟩ | ⟨k,h⟩ | ⟨k,h⟩
  · obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact seed_normalize_head a (seed_node_head p m e a ha)
  · obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact seed_normalize_head a (seed_root_head p m t e a ha)
  · obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact seed_normalize_head a (seed_centre_head m e a ha)
  · exact seed_tdn_head k e s h
  · exact seed_odd_head k e s h

theorem seed_foreign : Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family .seed) :=
  foreign_head _ seed_source_head

theorem return_native_spell_head (l : Tile.Construction.Return.Source.SourceLabel) :
    Head l.spell := by
  cases l <;> dsimp only [Tile.Construction.Return.Source.SourceLabel.spell] <;> (open Tile.Checker.TreeStock in (
                                                                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))

/-- Strip the source driver once, retaining a fixed prefix that the later
side replacement cannot change. The unknown wire body remains symbolic. -/
theorem return_stripped_prefix (l : Tile.Construction.Return.Source.SourceLabel) :
    ∃ head tail, Tile.Construction.Return.SourceDecomposition.stripDriver l.spell = head ++ tail ∧
      PrefixHead head ∧ Tile.Construction.Select.StoreSpelling.NoStartIn head "#side0" := by
  cases l with
  | prbClimb =>
    refine ⟨"c43-r1-win-climb[in]","",?_,?_,by decide⟩
    · decide
    · (open Tile.Checker.TreeStock in (
          (try simp only [Bool.false_eq_true, ↓reduceIte,
             ← String.append_assoc, String.reduceAppend]
           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                   (by decide +kernel))) | apply PrefixHead.append))))
  | retWire body =>
    have hne : (Tile.Construction.Return.Source.SourceLabel.retWire body).spell ≠
        "c43-r1-PRB:win-climb[in]" := by
      intro he
      have hp : ("c43-r1-RET:" : String).toList <+:
          (Tile.Construction.Return.Source.SourceLabel.retWire body).spell.toList := by
        change ("c43-r1-RET:" : String).toList <+:
          ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).toList
        rw [String.toList_append]
        exact List.prefix_append _ _
      rw [he] at hp
      exact (by decide : ¬ ("c43-r1-RET:" : String).toList <+:
        ("c43-r1-PRB:win-climb[in]" : String).toList) hp
    obtain ⟨tail,ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
      "" "c43-r1-RET:" "ret[" (body ++ "]") "c43-r1-"
      (by decide) (by decide) (by decide)
    simp only [String.empty_append] at ht
    refine ⟨"c43-r1-ret[",tail,?_,?_,by decide⟩
    · unfold Tile.Construction.Return.SourceDecomposition.stripDriver
      rw [if_neg hne]
      simpa only [Tile.Construction.Return.Source.SourceLabel.spell,← String.append_assoc,
          String.reduceAppend] using ht
    · (open Tile.Checker.TreeStock in (
          (try simp only [Bool.false_eq_true, ↓reduceIte,
             ← String.append_assoc, String.reduceAppend]
           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                   (by decide +kernel))) | apply PrefixHead.append))))
  | seedLink =>
    obtain ⟨tail,ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
      "" "c43-r1-RET:" "seed-link" "" "c43-r1-"
      (by decide) (by decide) (by decide)
    simp only [String.empty_append] at ht
    refine ⟨"c43-r1-seed-link",tail,?_,?_,by decide⟩
    · change (("c43-r1-RET:" ++ ("seed-link" ++ "")).replace
        "c43-r1-RET:" "c43-r1-") = _
      simpa only [← String.append_assoc,String.reduceAppend] using ht
    · (open Tile.Checker.TreeStock in (
          (try simp only [Bool.false_eq_true, ↓reduceIte,
             ← String.append_assoc, String.reduceAppend]
           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                   (by decide +kernel))) | apply PrefixHead.append))))
  | centre =>
    obtain ⟨tail,ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
      "" "c43-r1-RET:" "R5-centre-port[]" "" "c43-r1-"
      (by decide) (by decide) (by decide)
    simp only [String.empty_append] at ht
    refine ⟨"c43-r1-R5-centre-port[]",tail,?_,?_,by decide⟩
    · change (("c43-r1-RET:" ++ ("R5-centre-port[]" ++ "")).replace
        "c43-r1-RET:" "c43-r1-") = _
      simpa only [← String.append_assoc,String.reduceAppend] using ht
    · (open Tile.Checker.TreeStock in (
          (try simp only [Bool.false_eq_true, ↓reduceIte,
             ← String.append_assoc, String.reduceAppend]
           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                   (by decide +kernel))) | apply PrefixHead.append))))

theorem return_repair_name_head (g : Tile.Construction.Return.Generated.Label) :
    Head (Tile.Construction.Return.SourceDecomposition.repairName g) := by
  obtain ⟨head,tail,ht,hh,_⟩ := return_stripped_prefix (Tile.Construction.Return.RoleData.decode g)
  unfold Tile.Construction.Return.SourceDecomposition.repairName
      Tile.Construction.Return.SourceDecomposition.sourceName
      Tile.Construction.Return.RoleData.labelName
  rw [ht]
  exact Head.of_prefix ((hh.append tail).append "#side0")

theorem return_side_name_head (side : Fin 4)
    (g : Tile.Construction.Return.Generated.Label) :
    Head (Tile.Construction.Return.Side.sideLabel side
        (Tile.Construction.Return.SourceDecomposition.repairName g)) := by
  obtain ⟨head,tail,ht,hh,hn⟩ := return_stripped_prefix (Tile.Construction.Return.RoleData.decode g)
  unfold Tile.Construction.Return.Side.sideLabel
      Tile.Construction.Return.SourceDecomposition.repairName
    Tile.Construction.Return.SourceDecomposition.sourceName
        Tile.Construction.Return.RoleData.labelName
  rw [ht,String.append_assoc]
  obtain ⟨tail',hr⟩ := Tile.Construction.Select.StoreSpelling.replace_keep head (tail ++ "#side0")
    "#side0" ("#side" ++ toString side.val) (by decide) hn
  rw [hr]
  exact Head.of_prefix (hh.append tail')

/-- A source-row list contributes only mapped source label names. The list
and optional source-tile lookup are arbitrary and never evaluated. -/
theorem return_repair_list_labels (rows : List (Fin 305)) :
    (Tile.Construction.Family.Family.ofList (rows.filterMap
        Tile.Construction.Return.SourceDecomposition.repairTile?)).FaceLabelsIn
      (fun _ s => ∃ g, Tile.Construction.Return.SourceDecomposition.repairName g = s) := by
  intro i e s h
  have hi := i.property
  change i.val ∈ (rows.filterMap Tile.Construction.Return.SourceDecomposition.repairTile?).toFinset
      at hi
  obtain ⟨r,_,hr⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hi)
  unfold Tile.Construction.Return.SourceDecomposition.repairTile? at hr
  obtain ⟨a,_,ha⟩ := Option.map_eq_some_iff.mp hr
  change i.val e = some s at h
  rw [← ha] at h
  obtain ⟨g,_,hg⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g,hg⟩

theorem return_repair_labels : Tile.Construction.Return.SourceDecomposition.repair194.FaceLabelsIn
    (fun _ s => ∃ g, Tile.Construction.Return.SourceDecomposition.repairName g = s) := by
  intro i e s h
  rcases i with (i | i) | i
  · exact return_repair_list_labels Tile.Construction.Return.RoleData.walk11Continuation i.val e s h
  · exact return_repair_list_labels Tile.Construction.Return.RoleData.realC i e s h
  · exact return_repair_list_labels Tile.Construction.Return.RoleData.realD i e s h

theorem return_native_head : FaceHead Tile.Construction.Return.SourceDecomposition.native255 := by
  intro i e s h
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact return_native_spell_head (Tile.Construction.Return.RoleData.decode g)

theorem return_repair_head : FaceHead Tile.Construction.Return.SourceDecomposition.repair194 := by
  intro i e s h
  obtain ⟨g,rfl⟩ := return_repair_labels i e s h
  exact return_repair_name_head g

theorem return_base_head : FaceHead Tile.Construction.Return.SourceDecomposition.base :=
  faceHead_union return_native_head return_repair_head

theorem return_foreign (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.ret k)) :=
  foreign_frozen _ (fun i e s h => head_separated s (return_base_head i e s h)) k

theorem return_side_head (side : Fin 4) : FaceHead
    (Tile.Construction.Return.Side.sideBase side) := by
  intro i e s h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g,rfl⟩ := return_repair_labels i _ a ha
  exact return_side_name_head side g

theorem return_side_foreign (side : Fin 3) (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.retSide side k)) :=
  foreign_frozen _ (fun i e s h => head_separated s
    (return_side_head (Tile.Construction.Return.Side.sideOfId side) i e s h)) k

theorem listHead_append {xs ys : List (PhysicalTile 3 String)}
    (hx : ListHead xs) (hy : ListHead ys) : ListHead (xs ++ ys) := by
  intro t ht e s h
  rcases List.mem_append.mp ht with ht | ht
  · exact hx t ht e s h
  · exact hy t ht e s h

theorem listHead_singleton (t : PhysicalTile 3 String)
    (ht : ∀ (e : Direction 3) (s : String), t e = some s → Head s) : ListHead [t] := by
  intro u hu
  have he : u = t := by simpa only [List.mem_singleton] using hu
  subst u
  exact ht

theorem listHead_flatMap {α : Type} (xs : List α)
    (f : α → List (PhysicalTile 3 String))
    (hf : ∀ a, ListHead (f a)) : ListHead (xs.flatMap f) := by
  intro t ht e s h
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ht
  exact hf a t ha e s h

theorem drp_label_head (s : String) : Head (Tile.Construction.Labels.DRPString.drp s) := by
  dsimp only [Tile.Construction.Labels.DRPString.drp]
  (open Tile.Checker.TreeStock in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem drp_route_edge_head (p : Bool) (key phase : String) (n : Nat) :
    Head (Tile.Construction.Labels.DRPString.routeEdge p key phase n) := drp_label_head _

theorem drp_lower_edge_head (p : Bool) (key : String) (first : Bool) (n : Nat) :
    Head (Tile.Construction.Labels.DRPString.lowerEdge p key first n) := drp_label_head _

theorem drp_route_port_head (p : Bool) (key name : String) :
    Head (Tile.Construction.Labels.DRPString.routePort p key name) := drp_label_head _

theorem drp_lower_port_head (p : Bool) (key : String) (first : Bool) :
    Head (Tile.Construction.Labels.DRPString.lowerPort p key first) := drp_label_head _

theorem drp_old_launch_head (p : Bool) : Head (Tile.Construction.Labels.DRPString.oldLaunch p) := by
  cases p <;> dsimp only [Tile.Construction.Labels.DRPString.oldLaunch] <;> (open Tile.Checker.TreeStock in (
                                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

theorem drp_cont_launch_head (p : Bool) : Head (Tile.Construction.Labels.DRPString.contLaunch p) :=
    drp_label_head _

theorem drp_launch_head (p cont : Bool) :
    Head (if cont then Tile.Construction.Labels.DRPString.contLaunch p else
                        Tile.Construction.Labels.DRPString.oldLaunch p) := by
  split_ifs
  · exact drp_cont_launch_head p
  · exact drp_old_launch_head p

theorem drp_serial_head (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Head incoming) (hedge : ∀ n, Head (edge n)) (hfinal : Head finalFace.2)
    (i : Fin points.length) (e : Direction 3) (s : String)
    (h : Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace i e =
        some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.serialTile at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals first | exact hin | exact hedge _ | exact hfinal

theorem drp_serials_head (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Head incoming) (hedge : ∀ n, Head (edge n)) (hfinal : Head finalFace.2) :
    ListHead (Tile.Construction.Labels.DRPString.serialTiles points producer incoming edge
        finalFace) := by
  intro t ht e s h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact drp_serial_head points producer incoming edge finalFace hin hedge hfinal i e s h

theorem drp_tail_head (p : Bool) (key : String) (x : Int) :
    ListHead (Tile.Construction.Labels.DRPString.tailTiles p key x) :=
  drp_serials_head _ _ _ _ _ (drp_label_head _) (drp_route_edge_head p key "tail")
    (drp_route_port_head p key "reset-tail-fork")

theorem drp_lower_head (p : Bool) (key : String) (x : Int) (first : Bool) :
    ListHead (Tile.Construction.Labels.DRPString.lowerTiles p key x first) :=
  drp_serials_head _ _ _ _ _ (drp_lower_port_head p key first)
    (drp_lower_edge_head p key first) (drp_route_port_head p key "reset-west-in")

theorem drp_west_head (p : Bool) (key : String) (x : Int) :
    ListHead (Tile.Construction.Labels.DRPString.westTiles p key x) :=
  drp_serials_head _ _ _ _ _ (drp_route_port_head p key "reset-west-in")
    (drp_route_edge_head p key "west") (drp_route_port_head p key "reset-arrive")

theorem drp_head_tiles_head (p : Bool) (key launch : String) (hl : Head launch) :
    ListHead (Tile.Construction.Labels.DRPString.headTiles p key launch) :=
  drp_serials_head _ _ _ _ _ (drp_route_port_head p key "reset-upper")
    (drp_route_edge_head p key "head") hl

theorem drp_tail_fork_head (p : Bool) (key : String) (e : Direction 3) (s : String)
    (h : Tile.Construction.Labels.DRPString.tailFork p key e = some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.tailFork at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals exact drp_label_head _

theorem drp_middle_fork_head (p : Bool) (key : String) (e : Direction 3) (s : String)
    (h : Tile.Construction.Labels.DRPString.middleFork p key e = some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.middleFork at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals exact drp_label_head _

theorem drp_route_tiles_head (p cont : Bool) (n : Fin 5) :
    ListHead (Tile.Construction.Labels.DRPString.routeTiles p cont n) := by
  dsimp only [Tile.Construction.Labels.DRPString.routeTiles]
  apply listHead_append
  · apply listHead_append
    · exact listHead_append (drp_tail_head _ _ _)
        (listHead_singleton _ (drp_tail_fork_head _ _))
    · apply listHead_flatMap
      intro a
      exact listHead_append (listHead_append (drp_lower_head _ _ _ _) (drp_west_head _ _ _))
        (listHead_singleton _ (drp_middle_fork_head _ _))
  · exact drp_head_tiles_head _ _ _ (drp_launch_head _ _)

theorem drp_route_body_head (p cont : Bool) (n : Fin 5) :
    ListHead (Tile.Construction.Labels.DRPString.routeBodyTiles p cont n) := by
  intro t ht e s h
  exact drp_route_tiles_head p cont n t (List.mem_of_mem_dropLast ht) e s h

theorem drp_head_tile_head (p : Bool) (key launch : String) (hl : Head launch)
    (e : Direction 3) (s : String) (h : Tile.Construction.Labels.DRPString.headTile p key launch e =
        some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.headTile at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals first | exact hl | exact drp_label_head _

theorem sourcePrefix_append (pre s tail : String) (h : SourcePrefix pre s) :
    SourcePrefix pre (s ++ tail) := by
  unfold SourcePrefix at h ⊢
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem sourcePrefix_factor (pre s : String) (h : SourcePrefix pre s) :
    ∃ tail : String, s = pre ++ tail := by
  obtain ⟨tail,ht⟩ := h
  refine ⟨String.ofList tail,?_⟩
  apply String.toList_injective
  simpa only [String.toList_append,String.toList_ofList] using ht.symm

/-- The common north17 base wrapper starts with the FAN0 namespace header,
whatever the wrapped key. -/
theorem fan_northBase_prefix (raw : String) :
    SourcePrefix "c43-r1-FAN0:" (Tile.Construction.Passes.Fan.Spelling.northBase raw) := by
  dsimp only [Tile.Construction.Passes.Fan.Spelling.northBase]
  repeat (first | apply sourcePrefix_append | decide)

/-- Every north-port spelling starts with the FAN0 namespace header: all but
the bridge port are north17 base keys. -/
theorem fan_north_prefix (port : Tile.Construction.Passes.Fan.Core.NorthPort) :
    SourcePrefix "c43-r1-FAN0:" (Tile.Construction.Passes.Fan.Spelling.northPortSpell port) := by
  cases port
  case bridge tr number outgoing =>
    dsimp only [Tile.Construction.Passes.Fan.Spelling.northPortSpell]
    repeat (first | apply sourcePrefix_append | decide)
  all_goals exact fan_northBase_prefix _

/-- Guide port spellings start with the FAN0 header. -/
theorem fan_guide_prefix (p : Tile.Construction.Passes.Fan.Core.Parity) (st : Tile.Construction.Passes.Fan.Core.State) (port : Tile.Construction.Passes.Fan.Core.GuidePort) :
    SourcePrefix "c43-r1-FAN0:" (Tile.Construction.Passes.Fan.Spelling.guidePortSpell p st port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Fan.Spelling.guidePortSpell] <;> repeat (first | apply sourcePrefix_append | decide)

/-- Excursion port spellings start with the FAN0 header. -/
theorem fan_excursion_prefix (p : Tile.Construction.Passes.Fan.Core.Parity) (st : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (port : Tile.Construction.Passes.Fan.Core.ExcursionPort) :
    SourcePrefix "c43-r1-FAN0:" (Tile.Construction.Passes.Fan.Spelling.excursionPortSpell p st b port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Fan.Spelling.excursionPortSpell] <;> repeat (first | apply sourcePrefix_append | decide)

/-- West connector spellings start with the FAN0 header. -/
theorem fan_west_prefix (p : Tile.Construction.Passes.Fan.Core.Parity) (port : Tile.Construction.Passes.Fan.Core.WestPort) :
    SourcePrefix "c43-r1-FAN0:" (Tile.Construction.Passes.Fan.Core.westPortSpell p port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Fan.Core.westPortSpell] <;> repeat (first | apply sourcePrefix_append | decide)

/-- Release-route port spellings start with the FAN0 header. -/
theorem fan_route_prefix (p : Tile.Construction.Passes.Fan.Core.Parity) (port : Tile.Construction.Passes.Fan.Core.RoutePort) :
    SourcePrefix "c43-r1-FAN0:" (Tile.Construction.Passes.Fan.Spelling.routePortSpell p port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Fan.Spelling.routePortSpell] <;> repeat (first | apply sourcePrefix_append | decide)

theorem fan_spell_prefix (g : Tile.Construction.Passes.Fan.Core.Label) :
    SourcePrefix "c43-r1-FAN0:" (Tile.Construction.Passes.Fan.Spelling.spell g) ∨
      SourcePrefix "c43-r1-BF0:" (Tile.Construction.Passes.Fan.Spelling.spell g) := by
  cases g with
  | north port => exact Or.inl (fan_north_prefix port)
  | guide p st port => exact Or.inl (fan_guide_prefix p st port)
  | excursion p st b port => exact Or.inl (fan_excursion_prefix p st b port)
  | resetStart p key =>
    apply Or.inl
    dsimp only [Tile.Construction.Passes.Fan.Spelling.spell]
    repeat (first | apply sourcePrefix_append | decide)
  | west p port => exact Or.inl (fan_west_prefix p port)
  | route p port => exact Or.inl (fan_route_prefix p port)
  | gateWire p bay =>
    apply Or.inl
    dsimp only [Tile.Construction.Passes.Fan.Spelling.spell, Tile.Construction.Passes.Fan.Core.gateWireSpell]
    repeat (first | apply sourcePrefix_append | decide)
  | bfLaunch p =>
    apply Or.inr
    dsimp only [Tile.Construction.Passes.Fan.Spelling.spell]
    repeat (first | apply sourcePrefix_append | decide)
  | bfReaderStart p =>
    apply Or.inr
    dsimp only [Tile.Construction.Passes.Fan.Spelling.spell]
    repeat (first | apply sourcePrefix_append | decide)

theorem fan_side_F (side : Fin 4) (tail : String) :
    ∃ rest, Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-FAN0:" ++ tail) =
        "c43-r1-F" ++ rest := by
  obtain ⟨r,hr⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
    "c43-r1-" "FAN0" "" (":" ++ tail) ("FAN" ++ toString side.val)
    (by decide) (by decide) (by decide)
  have hfirst : ("c43-r1-FAN0:" ++ tail).replace "FAN0" ("FAN" ++ toString side.val) =
      "c43-r1-F" ++ ("AN" ++ toString side.val ++ r) := by
    simpa only [String.empty_append,← String.append_assoc,String.reduceAppend] using hr
  obtain ⟨rest,hrest⟩ := Tile.Construction.Select.StoreSpelling.replace_keep "c43-r1-F"
    ("AN" ++ toString side.val ++ r) "BF0" ("BF" ++ toString side.val)
    (by decide) (by decide)
  exact ⟨rest,by simpa only [Tile.Construction.Passes.Fan.String.sideSpell,hfirst] using hrest⟩

theorem fan_side_B (side : Fin 4) (tail : String) :
    ∃ rest, Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-BF0:" ++ tail) =
        "c43-r1-B" ++ rest := by
  obtain ⟨r,hr⟩ := Tile.Construction.Select.StoreSpelling.replace_keep "c43-r1-BF0"
    (":" ++ tail) "FAN0" ("FAN" ++ toString side.val) (by decide) (by decide)
  obtain ⟨rest,hrest⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
    "c43-r1-" "BF0" "" r ("BF" ++ toString side.val)
    (by decide) (by decide) (by decide)
  have hfirst : ("c43-r1-BF0:" ++ tail).replace "FAN0" ("FAN" ++ toString side.val) =
      "c43-r1-BF0" ++ r := by
    simpa only [← String.append_assoc,String.reduceAppend] using hr
  refine ⟨"F" ++ toString side.val ++ rest,?_⟩
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  rw [hfirst]
  simpa only [String.empty_append,← String.append_assoc,String.reduceAppend] using hrest

theorem fan_label_separated (side : Fin 4) (g : Tile.Construction.Passes.Fan.Core.Label) :
    Separated (Tile.Construction.Passes.Fan.String.labelName side g) := by
  rcases fan_spell_prefix g with h | h
  · obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ h
    obtain ⟨rest,hr⟩ := fan_side_F side tail
    change Separated (Tile.Construction.Passes.Fan.String.sideSpell side
        (Tile.Construction.Passes.Fan.Spelling.spell g))
    rw [ht,hr]
    exact separated_namespace _ 'F' (char_append _ _ 7 'F' (by decide))
      (by decide) (by decide) (by decide)
  · obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ h
    obtain ⟨rest,hr⟩ := fan_side_B side tail
    change Separated (Tile.Construction.Passes.Fan.String.sideSpell side
        (Tile.Construction.Passes.Fan.Spelling.spell g))
    rw [ht,hr]
    exact separated_namespace _ 'B' (char_append _ _ 7 'B' (by decide))
      (by decide) (by decide) (by decide)

theorem fan_foreign (side : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.fan side)) := by
  apply foreign_frozen
  intro i e s h
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact fan_label_separated side g

theorem drp_probe_prefix (g : Tile.Construction.Prefix.ProbeReader.Label) :
    SourcePrefix "c43-r1-" (Tile.Construction.Prefix.ProbeReader.labelSpell g) := by
  cases g with
  | north port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.northPortSpell,
          Tile.Construction.Prefix.ProbeReader.northBase] <;> ((repeat (first | apply sourcePrefix_append | decide)))
  | guide p s port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.guidePortSpell] <;> ((repeat (first | apply sourcePrefix_append | decide)))
  | resetStart p key =>
    dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
    ((repeat (first | apply sourcePrefix_append | decide)))

theorem drp_native_label_head (g : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Labels.DRPSourceNative.nativeLabel g) := by
  obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ (drp_probe_prefix g)
  obtain ⟨rest,hr⟩ := Tile.Construction.Select.StoreSpelling.replace_keep "c43-r1-" tail
    "PROBE6.BAD" "DRP.c" (by decide) (by decide)
  obtain ⟨rest',hr'⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep "" "c43-r1-" "" rest
    "c43-r1-DRP:" (by decide) (by decide) (by decide)
  unfold Tile.Construction.Labels.DRPSourceNative.nativeLabel
  rw [ht,hr]
  simp only [String.empty_append] at hr'
  rw [hr']
  (open Tile.Checker.TreeStock in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem drp_native_tiles_head (p b : Bool) : ListHead
    (Tile.Construction.Labels.DRPSourceNative.nativeTiles p b) := by
  intro t ht e s h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact drp_native_label_head g

theorem drp_guide_head (p : Bool) : ListHead
    ((Tile.Construction.Prefix.ProbeGuide.guidePiece p .bad).map
      (fun qt => GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel qt.2)) := by
  intro t ht e s h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact drp_native_label_head g

theorem drp_station_fork_head (p : Bool) (e : Direction 3) (s : String)
    (h : Tile.Construction.Labels.DRPString.stationFork p e = some s) : Head s := by
  unfold Tile.Construction.Labels.DRPString.stationFork at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals exact drp_label_head _

theorem drp_station_tiles_head (p b : Bool) : ListHead
    (Tile.Construction.Labels.DRPString.stationTiles p b) :=
  listHead_append (listHead_append (drp_native_tiles_head p b) (drp_guide_head p))
    (listHead_singleton _ (drp_station_fork_head p))

theorem drp_raw_head (r : Tile.Construction.Labels.DRPString.SourceRole) (e : Direction 3)
    (s : String)
    (h : Tile.Construction.Labels.DRPString.rawGen r e = some s) : Head s := by
  rcases r with (⟨p,i⟩ | ⟨p,i⟩) | ⟨p,cont⟩
  · exact drp_station_tiles_head p.1 p.2 _ (List.getElem_mem i.isLt) e s h
  · exact drp_route_body_head p.1 p.2.1 p.2.2 _ (List.getElem_mem i.isLt) e s h
  · exact drp_head_tile_head _ _ _ (drp_launch_head p cont) e s h

theorem drp_source_head : FaceHead Tile.Construction.Labels.DRPString.base := by
  intro i e s h
  rcases Tile.Construction.Labels.LabelOwnershipR1DRP.base_sound i e s h with ⟨r,_,hr⟩ | hr
  · exact drp_raw_head r e s hr
  · exact drp_head_tile_head _ _ _ portLabel_head e s hr

theorem drp_foreign (k : Fin 4) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp k)) :=
  foreign_frozen _ (fun i e s h => head_separated s (drp_source_head i e s h)) k

theorem source_foreign_proof (f : Tile.Construction.Labels.Inventory.Fam) (hf : SourceForeign f) :
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family f) := by
  cases f with
  | drp k => exact drp_foreign k
  | fan side => exact fan_foreign side
  | ret k => exact return_foreign k
  | retSide side k => exact return_side_foreign side k
  | seed => exact seed_foreign
  | q6d k => exact q6d_foreign k
  | q6eStitch k => exact stitch_foreign k
  | _ => exact False.elim hf

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.DepositCatalogSources in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary in
open Tile.Construction.Passes.Delay.DepositCatalogForeign in
open Tile.Construction.Passes.Delay.DepositPrefixForeign in
theorem solution :
    ∀ (f : Tile.Construction.Labels.Inventory.Fam) (hf : SourceForeign f),
    Foreign (Tile.Construction.Labels.Inventory.r5Inventory.family f) :=
  @Tile.Construction.Passes.Delay.DepositCatalogSources.source_foreign_proof
end
