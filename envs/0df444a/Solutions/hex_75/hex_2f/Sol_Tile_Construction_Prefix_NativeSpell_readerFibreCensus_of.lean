-- Prove2me | solution 1 for Tile.Construction.Prefix.NativeSpell.readerFibreCensus_of
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:06:13.063527+00:00
-- url     : https://prove2.me/submissions/1f7827d7-486a-4bf9-ab6a-e7bf5926d19e

import Definitions.hex_75.hex_7c.Def_Tile_Construction_Labels_LabelOwnershipR1PrefixEvenStitch
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Theorems.hex_5f.hex_44.Thm_Tile_Construction_Prefix_EvenSourceLabels_family_stem
import Theorems.hex_f0.hex_8b.Thm_Tile_Construction_Prefix_ReaderCensus_f_owns
import Theorems.hex_33.hex_cc.Thm_Tile_Construction_Prefix_ReaderCensus_z10b_owns
import Definitions.hex_cd.hex_ed.Def_Tile_Construction_Seed_StaticFacts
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

-- source: Tile.Construction.Return.RetReplacePrefix
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetReplacePrefix

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem concat_slices (s : Slice) (a b c : s.Pos)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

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
      have hsplit : (s.slice! a b).copy =
          (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, concat_slices]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, concat_slices]

theorem hit_then_keep (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos mid bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs)
    (hm : IsLongestMatchAt pat pos mid) (hb : mid ≤ bound)
    (hn : ∀ q, mid ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = r ++ ((s.slice mid bound hb).copy ++ tail) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  cases hv with
  | endPos =>
    exact False.elim ((Std.not_lt_of_ge mid.le_endPos) hm.lt)
  | @matched xs a b hab hv =>
    have he : b = mid := hab.eq hm
    subst b
    obtain ⟨tail, ht⟩ := keep_from pat r hp s mid bound xs hv hb hn
    refine ⟨tail, ?_⟩
    change r ++ output r xs = r ++ ((s.slice mid bound hb).copy ++ tail)
    rw [ht]
  | @mismatched xs a b hab hnom hv =>
    exact False.elim (hnom pos (Std.le_refl _) hab hm.matchesAt)

/-- Replace the leading needle, then retain a protected stem. The tail is
arbitrary and may itself contain any number of later replacement needles. -/
theorem replace_hit_keep (pat p tail r : String)
    (hp : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ rest, (pat ++ (p ++ tail)).replace pat r = r ++ (p ++ rest) := by
  let s := (pat ++ (p ++ tail)).toSlice
  have he : s.copy = pat ++ (p ++ tail) := String.copy_toSlice
  let mid := Slice.Pos.ofEqAppend he
  have he' : s.copy = (pat ++ p) ++ tail :=
    he.trans (String.append_assoc ..).symm
  let bound := Slice.Pos.ofEqAppend he'
  have hmb : mid ≤ bound := by
    change pat.utf8ByteSize ≤ (pat ++ p).utf8ByteSize
    simp
  have hfirst : (s.slice s.startPos mid (Slice.Pos.startPos_le _)).copy = pat := by
    rw [Slice.slice_startPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]
  have hm : IsLongestMatchAt pat s.startPos mid := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
    simpa only [Slice.toByteArray_copy_slice] using
      congrArg String.toByteArray hfirst
  have hsegment : (s.slice mid bound hmb).copy = p := by
    have hh := concat_slices s s.startPos mid bound (Slice.Pos.startPos_le _) hmb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq] at hh
    exact (String.append_right_inj pat).mp hh
  have hno : ∀ q : s.Pos, mid ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q hlo hhi hmq
    have hlo' : pat.toByteArray.size ≤ q.offset.byteIdx := hlo
    have hhi' : q.offset.byteIdx < pat.toByteArray.size + p.toByteArray.size := by
      change q.offset.byteIdx < (pat ++ p).utf8ByteSize at hhi
      simpa using hhi
    have hrel : q.offset.byteIdx - pat.toByteArray.size < p.toByteArray.size := by
      omega
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hrel
    obtain ⟨hmatch_bound, hbytes⟩ :=
      (ForwardStringSearcher.matchesAt_iff_getElem hp).mp hmq
    have hz := hbytes k hk
    have key : s.copy.toByteArray =
        pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray) := by
      rw [he, String.toByteArray_append, String.toByteArray_append]
    have hind : q.offset.byteIdx + k - pat.toByteArray.size =
        (q.offset.byteIdx - pat.toByteArray.size) + k := by omega
    have hwhole_idx : q.offset.byteIdx + k < s.copy.toByteArray.size := by
      omega
    have hwhole : q.offset.byteIdx + k <
        (pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray)).size := by
      rw [← key]
      exact hwhole_idx
    have hinner_bound : q.offset.byteIdx + k - pat.toByteArray.size <
        (p.toByteArray ++ tail.toByteArray).size := by
      simp only [ByteArray.size_append]
      omega
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk,
      getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    have hleft : q.offset.byteIdx + k - pat.toByteArray.size < p.toByteArray.size := by
      rw [hind]
      exact hqk
    have houter :
        getElem (pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray))
            (q.offset.byteIdx + k) hwhole =
          getElem (p.toByteArray ++ tail.toByteArray)
            (q.offset.byteIdx + k - pat.toByteArray.size) hinner_bound := by
      exact ByteArray.getElem_append_right (by omega)
    have hinner :
        getElem (p.toByteArray ++ tail.toByteArray)
            (q.offset.byteIdx + k - pat.toByteArray.size) hinner_bound =
          getElem p.toByteArray (q.offset.byteIdx + k - pat.toByteArray.size) hleft :=
      ByteArray.getElem_append_left hleft
    have hidx : q.offset.byteIdx - pat.toByteArray.size + k =
        q.offset.byteIdx + k - pat.toByteArray.size := by omega
    have hfin :
        (⟨q.offset.byteIdx - pat.toByteArray.size + k, hqk⟩ :
          Fin p.toByteArray.size) =
        ⟨q.offset.byteIdx + k - pat.toByteArray.size, hleft⟩ :=
      Fin.ext hidx
    have hsame :
        p.toByteArray[q.offset.byteIdx - pat.toByteArray.size + k]'hqk =
          p.toByteArray[q.offset.byteIdx + k - pat.toByteArray.size]'hleft :=
      congrArg (fun i : Fin p.toByteArray.size => p.toByteArray[i.val]'i.isLt) hfin
    calc
      getElem p.toByteArray (q.offset.byteIdx - pat.toByteArray.size + k) hqk =
          getElem p.toByteArray (q.offset.byteIdx + k - pat.toByteArray.size) hleft :=
        hsame
      _ = getElem (p.toByteArray ++ tail.toByteArray)
          (q.offset.byteIdx + k - pat.toByteArray.size) hinner_bound := hinner.symm
      _ = getElem (pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray))
          (q.offset.byteIdx + k) hwhole := houter.symm
  have hv :=
    (ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList s
  obtain ⟨rest, hr⟩ :=
    hit_then_keep pat r hp s s.startPos mid bound _ hv hm hmb hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hp _ hv, hr, hsegment]

end Tile.Construction.Return.RetReplacePrefix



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

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Source faces obey the grammar by endpoint provenance, without a stock scan. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | tailRest i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | lower ph i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | west i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace, Direction.opposite, AxisSign.opposite]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | head i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | tailFork | middleFork =>
    simp only [sourceFaces] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]

/-- All source-family faces satisfy the direct grammar. -/
theorem stringFamily_faceLabelsIn (side : Fin 4) :
    (stringFamily side).FaceLabelsIn (baseAllows side) := by
  intro i d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.parity, i.key, p, sourceFaces_portFace i.role d p hp, hs⟩

end Tile.Construction.Family.SelectKeyedRoute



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

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



end

-- source: Tile.Construction.Frames.FrozenBgate
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenBgate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp zp)

theorem stock_family (j : Fin 4) :
    (family j).stock = {frameKey j} := by
  rw [family, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_ofList]
  simp [frameKey]

end Tile.Construction.Frames.FrozenBgate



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

theorem typed_faces : typedFamily.FaceLabelsIn TypedAllows := by
  intro i d g h
  change (nativeTile i.2 ((rot i.1).symm d)).map (fun b => (i.1,b)) = some g at h
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.2, (nativeTile_some_iff _ _ _).mp hb⟩

theorem string_faces : stringFamily.FaceLabelsIn allows0 := by
  intro i d s h
  change (typedFamily.gen i d).map spell = some s at h
  obtain ⟨g,hg,hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g,typed_faces i d g hg,hs⟩

/-- All outer frames retain the same source-role witness and append one suffix. -/
theorem framed_faces (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j stringFamily).FaceLabelsIn (allows j) := by
  intro i d s h
  change (stringFamily.gen i ((rot j).symm d)).map (Tile.Construction.Frames.Frozen.label j) =
      some s at h
  obtain ⟨s0,hs0,hs⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g,hg,rfl⟩ := string_faces i _ s0 hs0
  exact ⟨g,hg,hs⟩

/-- The unframed installed leaf satisfies the frame-zero grammar. -/
theorem string_faces_zero : stringFamily.FaceLabelsIn (allows 0) := by
  intro i d s h
  apply framed_faces 0 i d s
  simpa only [Tile.Construction.Frames.Frozen.family_gen_zero] using h

end Tile.Construction.Race.Race55Source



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

-- source: Tile.Construction.Labels.DRPString
section

set_option autoImplicit false

namespace Tile.Construction.Labels.DRPString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

set_option backward.isDefEq.respectTransparency false in
theorem mem_stock_base_iff (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      (∃ i : SourceRole, keepRaw i ∧ rawGen i = t) ∨ t = repairedHead := by
  rw [base, Tile.Construction.Family.Family.stock_union, Finset.mem_union,
    Tile.Construction.Family.Family.mem_stock_restrict,
        Tile.Construction.Family.Family.stock_ofList]
  change (∃ i : SourceRole, keepRaw i ∧ rawGen i = t) ∨
    t ∈ ([repairedHead] : List (PhysicalTile 3 String)).toFinset ↔ _
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert]
  simp

theorem stock_frame (j : Fin 4) :
    (frame j).stock = base.stock.image (Tile.Construction.Frames.Frozen.tile j) := by
  exact Tile.Construction.Frames.Frozen.stock_family j base

theorem mem_stock_frame_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (frame j).stock ↔
      (∃ i : SourceRole, keepRaw i ∧ Tile.Construction.Frames.Frozen.tile j (rawGen i) = t) ∨
      Tile.Construction.Frames.Frozen.tile j repairedHead = t := by
  rw [stock_frame, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases (mem_stock_base_iff s).mp hs with ⟨i, hi, rfl⟩ | rfl
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨rawGen i, (mem_stock_base_iff _).mpr (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨repairedHead, (mem_stock_base_iff _).mpr (Or.inr rfl), rfl⟩

end Tile.Construction.Labels.DRPString



end

-- source: Tile.Construction.Frames.FrozenFamilies
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenFamilies

theorem stock_frame (b : Base) (j : Fin 4) :
    (frame b j).stock = (source b).stock.image (Tile.Construction.Frames.Frozen.tile j) :=
  Tile.Construction.Frames.Frozen.stock_family j (source b)

end Tile.Construction.Frames.FrozenFamilies



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch

open Tile.ATAM Tile.Geometry

/-- Each canonical physical splice index has a source role, so its occupied
faces satisfy the constructor grammar even after physical deduplication. -/
theorem source_sound :
    Tile.Construction.Prefix.Stitch.family.FaceLabelsIn sourceAllows := by
  intro i e l h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some l at h
  rw [← hr] at h
  cases r with
  | workingReset p k => exact Or.inl ⟨p, k, h⟩
  | resetFork b => exact Or.inr (Or.inl ⟨b, h⟩)
  | periodicReturn r => exact Or.inr (Or.inr (Or.inl ⟨r, h⟩))
  | capReentry => exact Or.inr (Or.inr (Or.inr h))

/-- All source-generated frame images satisfy the rotated constructor grammar. -/
theorem frame_sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Stitch.family.gen i) e =
      some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Prefix.Stitch.family.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, source_sound i _ s hs, hl.symm⟩

/-- The installed family uses the direct structural source at frame zero and
its physical frame images at frames one through three. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)).FaceLabelsIn
        (allows j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    intro i e l h
    have h0 := frame_sound (0 : Fin 4) i e l
    apply h0
    simpa [Tile.Construction.Frames.FrozenFamilies.frame,
        Tile.Construction.Frames.FrozenFamilies.source,
      Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simpa [hj] using frame_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch



end

-- source: Tile.Construction.Labels.LabelOwnershipCBP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipCBP

open Tile.ATAM Tile.Geometry

theorem station_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stationStringFamily side).FaceLabelsIn
        (stationAllows side) := by
  intro i e s h
  change ((Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e).map
    (Tile.Construction.Family.SelectSpelling.spell side) = some s at h
  obtain ⟨l, hl, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, l, hl, hs⟩

theorem native_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stringFamily side).FaceLabelsIn (nativeAllows side) := by
  intro i e s h
  cases i with
  | inl i => exact Or.inl (station_sound side i e s h)
  | inr i =>
    exact Or.inr
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily_faceLabelsIn side i e s h)

theorem frame_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side) := by
  intro i e l h
  change ((Tile.Construction.Family.Select.stringFamily side).gen i
    ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side).val)).symm e)).map
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, native_sound side i _ s hs, hl⟩

theorem installed_sound (side : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).FaceLabelsIn
      (allows side) := by
  change (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side)
  exact frame_sound side

end Tile.Construction.Labels.LabelOwnershipCBP



end

-- source: Tile.Construction.Labels.LabelOwnershipRace55
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipRace55

/-- Every occupied face in an installed RACE55 frame has an independent
source-role port witness, transported by that frame's rotation and spelling. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.race55 j)).FaceLabelsIn
      (Tile.Construction.Race.Race55Source.allows j) := by
  change (if j.val = 0 then Tile.Construction.Race.Race55Source.stringFamily
    else Tile.Construction.Frames.Frozen.family j
            Tile.Construction.Race.Race55Source.stringFamily).FaceLabelsIn
      (Tile.Construction.Race.Race55Source.allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using Tile.Construction.Race.Race55Source.string_faces_zero
  · simpa [hj] using Tile.Construction.Race.Race55Source.framed_faces j

end Tile.Construction.Labels.LabelOwnershipRace55



end

-- source: Tile.Construction.Prefix.Lo3ForeignBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Lo3ForeignBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Labels.Inventory

/-- Rotation in the horizontal plane preserves the gate's blank lower face. -/
theorem bgate_blank (j : Fin 4) : Tile.Construction.Frames.FrozenBgate.frameKey j zm = none := by
  fin_cases j <;> decide +kernel

/-- Replacing a horizontal side input does not change the blank lower face. -/
theorem bgateSide_blank (side j : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.key side j zm = none := by
  fin_cases side <;> fin_cases j <;> decide +kernel

/-- All origin gates retain the same blank lower face. -/
theorem originGate_blank (j : Fin 4) : Tile.Construction.Family.OriginE.gateTile j zm = none := by
  fin_cases j <;> decide +kernel

/-- The origin seal has only a horizontal input and an upward output. -/
theorem originSeal_blank (j : Fin 4) : Tile.Construction.Family.OriginE.rotate j
    Tile.Construction.Family.OriginE.seal0 zm = none := by
  fin_cases j <;> decide +kernel

end Tile.Construction.Prefix.Lo3ForeignBoundary



end

-- source: Tile.Construction.Prefix.PrefixLo3ForeignStrings
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Q6Lo3ForeignResidual

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Labels.Inventory

open Tile.Construction.Prefix.Lo3ForeignBoundary

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

/-- If the initial search interval is a match, replacement begins with the
replacement text, regardless of subsequent matches. -/
theorem output_leading_prefix (pat replacement : String) (hp : pat ≠ "")
    (source : String.Slice) (pos q : source.Pos) (steps : List (SearchStep source))
    (hq : IsLongestMatchAt pat pos q) (hv : IsValidSearchFrom pat pos steps) :
    ∃ tail, output replacement steps = replacement ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  cases hv with
  | endPos => exact False.elim (Std.not_lt_of_ge q.le_endPos hq.lt)
  | @matched steps a b hm hv =>
    exact ⟨output replacement steps, by simp [output, chunk]⟩
  | mismatched hab hn hv =>
    exact False.elim (hn _ (Std.le_refl _) hab hq.matchesAt)

/-- Replacing a nonempty initial token preserves its replacement as a prefix. -/
theorem replace_initial_prefix (pat tail replacement : String) (hp : pat ≠ "") :
    ∃ rest, (pat ++ tail).replace pat replacement = replacement ++ rest := by
  let source := (pat ++ tail).toSlice
  have he : source.copy = pat ++ tail := String.copy_toSlice
  let q := String.Slice.Pos.ofEqAppend he
  have hq : IsLongestMatchAt pat source.startPos q := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
    have hc := congrArg String.toByteArray
      (String.Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq
    simpa only [← String.Slice.slice_startPos, String.Slice.toByteArray_copy_slice,
      String.Slice.offset_startPos, String.Pos.Raw.byteIdx_zero] using hc
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList source
  rw [replace_of_certificate (pat ++ tail) pat replacement hp _ hv]
  exact output_leading_prefix pat replacement hp source source.startPos q _ hq hv

end Tile.Construction.Prefix.Q6Lo3ForeignResidual



end

-- source: Tile.Construction.Prefix.PrefixLo3DRPRoleSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixLo3DRPRoleSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Spelling

open Tile.Construction.Labels.Inventory

theorem drp_private (a : String) : PrivateLabel
    (Tile.Construction.Labels.DRPString.drp a) := by
  simp [PrivateLabel, Tile.Construction.Labels.DRPString.drp, String.toList_append]

theorem SourcePre.lit {p a : String} (h : p.toList <+: a.toList) :
    SourcePre p a := by
  obtain ⟨tail, ht⟩ := h
  refine ⟨String.ofList tail, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem SourcePre.append {p a : String} (h : SourcePre p a) (tail : String) :
    SourcePre p (a ++ tail) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ tail, String.append_assoc ..⟩

theorem nativeLabel_private (g : Tile.Construction.Prefix.ProbeReader.Label) :
    PrivateLabel (Tile.Construction.Labels.DRPSourceNative.nativeLabel g) := by
  have hp : SourcePre "c43-r1-" (Tile.Construction.Prefix.ProbeReader.labelSpell g) := by
    cases g with
    | north port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.northPortSpell,
              Tile.Construction.Prefix.ProbeReader.northBase]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | guide p s port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.guidePortSpell]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | resetStart p k =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
      simp only [String.append_assoc]
      exact SourcePre.append (SourcePre.lit (by decide)) _
  obtain ⟨tail, ht⟩ := hp
  obtain ⟨rest, hr⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
    "c43-r1-" tail "PROBE6.BAD" "DRP.c" (by decide) (by
      intro i hi
      change i < 7 at hi
      interval_cases i <;> decide +kernel +revert)
  obtain ⟨out, ho⟩ := Tile.Construction.Prefix.Q6Lo3ForeignResidual.replace_initial_prefix
    "c43-r1-" rest "c43-r1-DRP:" (by decide)
  unfold Tile.Construction.Labels.DRPSourceNative.nativeLabel
  rw [ht,hr,ho]
  exact drp_private out

theorem native_tile_private (t : PhysicalTile 3
    Tile.Construction.Prefix.ProbeReader.Label) :
    PrivateTile (GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel t) := by
  intro d a ha
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact nativeLabel_private g

theorem station_private (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.stationTiles p b) : PrivateTile t := by
  simp only [Tile.Construction.Labels.DRPString.stationTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with (ht | ht) | rfl
  · simp only [Tile.Construction.Labels.DRPSourceNative.nativeTiles,
      Tile.Construction.Labels.DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_tile_private u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_tile_private u
  · intro d a ha
    unfold Tile.Construction.Labels.DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> apply drp_private

theorem serial_private (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : PrivateLabel incoming) (hedge : ∀ n, PrivateLabel (edge n))
    (hfinal : PrivateLabel finalFace.2) (i : Fin points.length) :
    PrivateTile (Tile.Construction.Labels.DRPString.serialTile points producer incoming edge
        finalFace i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [Tile.Construction.Labels.DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha <;> cases ha
  all_goals first | exact hin | exact hedge _ | exact hfinal

theorem serial_list_private (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : PrivateLabel incoming) (hedge : ∀ n, PrivateLabel (edge n))
    (hfinal : PrivateLabel finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.serialTiles points producer incoming edge
        finalFace) :
    PrivateTile t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_private points producer incoming edge finalFace hin hedge hfinal i

theorem route_label_private (p : Bool) (key name : String) :
    PrivateLabel (Tile.Construction.Labels.DRPString.routePort p key name) := drp_private _

theorem lower_label_private (p : Bool) (key : String) (first : Bool) :
    PrivateLabel (Tile.Construction.Labels.DRPString.lowerPort p key first) := drp_private _

theorem edge_private (p : Bool) (key phase : String) (n : Nat) :
    PrivateLabel (Tile.Construction.Labels.DRPString.routeEdge p key phase n) := drp_private _

theorem lower_edge_private (p : Bool) (key : String) (first : Bool) (n : Nat) :
    PrivateLabel (Tile.Construction.Labels.DRPString.lowerEdge p key first n) := drp_private _

theorem tail_private (p : Bool) (key : String) (x : Int)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Labels.DRPString.tailTiles p key x) :
        PrivateTile t :=
  serial_list_private (Tile.Construction.Labels.DRPString.tailPoints x) (x,1,0)
    (Tile.Construction.Labels.DRPString.drp ("reset-start[" ++
        Tile.Construction.Labels.DRPString.parityText p ++ "," ++ key ++ "]"))
    (Tile.Construction.Labels.DRPString.routeEdge p key "tail")
        (xm, Tile.Construction.Labels.DRPString.routePort p key "reset-tail-fork")
    (drp_private _) (edge_private p key "tail")
    (route_label_private p key "reset-tail-fork") t ht

theorem lower_private (p : Bool) (key : String) (x : Int) (first : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Labels.DRPString.lowerTiles p key x
        first) : PrivateTile t :=
  serial_list_private (Tile.Construction.Labels.DRPString.lowerPoints x first) (x,8,5)
    (Tile.Construction.Labels.DRPString.lowerPort p key first)
        (Tile.Construction.Labels.DRPString.lowerEdge p key first)
    (xm, Tile.Construction.Labels.DRPString.routePort p key "reset-west-in")
        (lower_label_private p key first)
    (lower_edge_private p key first) (route_label_private p key "reset-west-in") t ht

theorem west_private (p : Bool) (key : String) (x : Int)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Labels.DRPString.westTiles p key x) :
        PrivateTile t :=
  serial_list_private (Tile.Construction.Labels.DRPString.westPoints x) (x-1,8,5)
    (Tile.Construction.Labels.DRPString.routePort p key "reset-west-in")
        (Tile.Construction.Labels.DRPString.routeEdge p key "west")
    (xm, Tile.Construction.Labels.DRPString.routePort p key "reset-arrive")
        (route_label_private p key "reset-west-in")
    (edge_private p key "west") (route_label_private p key "reset-arrive") t ht

theorem tail_fork_private (p : Bool) (key : String) :
    PrivateTile (Tile.Construction.Labels.DRPString.tailFork p key) := by
  intro d a ha
  unfold Tile.Construction.Labels.DRPString.tailFork at ha
  split_ifs at ha <;> cases ha <;> apply drp_private

theorem middle_fork_private (p : Bool) (key : String) :
    PrivateTile (Tile.Construction.Labels.DRPString.middleFork p key) := by
  intro d a ha
  unfold Tile.Construction.Labels.DRPString.middleFork at ha
  split_ifs at ha <;> cases ha <;> apply drp_private

theorem launch_private (p cont : Bool) :
    PrivateLabel (if cont then Tile.Construction.Labels.DRPString.contLaunch p else
                                Tile.Construction.Labels.DRPString.oldLaunch p) := by
  cases cont <;> cases p <;>
    simp [PrivateLabel, Tile.Construction.Labels.DRPString.contLaunch,
        Tile.Construction.Labels.DRPString.oldLaunch, Tile.Construction.Labels.DRPString.drp,
      String.toList_append]

theorem head_private (p cont : Bool) (key : String)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.headTiles p key
      (if cont then Tile.Construction.Labels.DRPString.contLaunch p else
                      Tile.Construction.Labels.DRPString.oldLaunch p)) : PrivateTile t :=
  serial_list_private Tile.Construction.Labels.DRPString.headPoints (-1,8,5) _ _ _
      (route_label_private p key "reset-upper")
    (edge_private p key "head") (launch_private p cont) t ht

theorem route_private (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.routeTiles p cont n) : PrivateTile t := by
  simp only [Tile.Construction.Labels.DRPString.routeTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with ((ht | rfl) | ht) | ht
  · exact tail_private _ _ _ t ht
  · exact tail_fork_private _ _
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact lower_private _ _ _ _ t ht
    · exact west_private _ _ _ t ht
    · exact middle_fork_private _ _
  · exact head_private _ _ _ t ht

/-- Every raw role carries only DRP/BF labels; arbitrary route length and
source positions are handled by list membership and the serial constructor. -/
theorem raw_zm_private (i : Tile.Construction.Labels.DRPString.SourceRole) :
    match Tile.Construction.Labels.DRPString.rawGen i zm with
    | none => True
    | some a => a.toList[7]? ≠ some 'n' := by
  have h : PrivateTile (Tile.Construction.Labels.DRPString.rawGen i) := by
    rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
    · exact station_private _ _ _ (List.getElem_mem k.isLt)
    · exact route_private _ _ _ _
        (List.mem_of_mem_dropLast (List.getElem_mem k.isLt))
    · intro d a ha
      simp only [Tile.Construction.Labels.DRPString.rawGen,
          Tile.Construction.Labels.DRPString.routeHead, Tile.Construction.Labels.DRPString.headTile]
          at ha
      split_ifs at ha <;> cases ha
      · exact edge_private p (Tile.Construction.Labels.DRPString.keyText cont) "head" 49
      · exact launch_private p true
      · exact launch_private p false
  cases he : Tile.Construction.Labels.DRPString.rawGen i zm with
  | none => trivial
  | some a => exact h zm a he

/-- The replacement head receives a private route edge from below. -/
theorem repaired_zm_private :
    match Tile.Construction.Labels.DRPString.repairedHead zm with
    | none => True
    | some a => a.toList[7]? ≠ some 'n' := by
  simp [Tile.Construction.Labels.DRPString.repairedHead,
      Tile.Construction.Labels.DRPString.headTile, Tile.Construction.Labels.DRPString.routeEdge,
    Tile.Construction.Labels.DRPString.routeLabel, Tile.Construction.Labels.DRPString.drp, zm, zp]

end Tile.Construction.Prefix.PrefixLo3DRPRoleSeparation



end

-- source: Tile.Construction.Seed.A7SeedStatic
section

set_option autoImplicit false

namespace Tile.Construction.Seed.A7SeedStatic

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Seed.CodeBuilderSeedDecoder

/-- Only the two vertical private bonds occur on a normalized source
SEED constructor's downward face. Masks and source roles remain symbolic. -/
theorem source_zm_label (i : Tile.Construction.Family.Seed.rawFamily.Index) (ℓ : String)
    (hℓ : GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.rawFamily.gen i)
      Tile.Checker.TreeStock.zm = some ℓ) :
    ℓ = "SEED:zm" ∨ ℓ = "SEED:zp" := by
  /- Reduce the physical `zm` face once, before unfolding any constructor. -/
  have source_tile_zm (f : Fin 6 → GluePort String) :
      Tile.Construction.Family.Seed.tile f Tile.Checker.TreeStock.zm = f (4 : Fin 6) := by
    simp [Tile.Construction.Family.Seed.tile,
      Tile.Checker.TreeStock.zm,
      Tile.Checker.TreeStock.xm,
      Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.ym,
      Tile.Checker.TreeStock.yp]

  /- Closed normalization facts.  No symbolic parent, mask, or launch tag is
     present while these definitions reduce. -/
  have normalized_bond_zm :
      Option.map Tile.Construction.Family.Seed.normalize (Tile.Construction.Family.Seed.bond 4) =
        some "SEED:zm" := by
    rfl
  have normalized_bond_zp :
      Option.map Tile.Construction.Family.Seed.normalize
          (Tile.Construction.Family.Seed.bond (Tile.Construction.Family.Seed.oppositeCode 4)) =
        some "SEED:zp" := by
    rfl

  have fin4_nat : (4 : Fin 6).val = (4 : Nat) := rfl

  rcases i with ⟨parent, mask⟩ | (⟨parent, mask, tag⟩ | mask)

  · /- `node`: side 4 is either the parent, one selected child, or blank. -/
    change Option.map Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.node parent mask Tile.Checker.TreeStock.zm) = some ℓ at hℓ
    simp only [Tile.Construction.Family.Seed.node, source_tile_zm] at hℓ
    simp only [fin4_nat] at hℓ

    by_cases hp : parent = (4 : Fin 6)
    · subst parent
      simp only [fin4_nat] at hℓ
      simp only [if_true, normalized_bond_zp] at hℓ
      exact Or.inr (Option.some.inj hℓ).symm
    · have hside : (4 : Fin 6) ≠ parent := Ne.symm hp
      rw [if_neg hside] at hℓ
      by_cases hb :
          Nat.testBit mask.val
            (if (4 : Nat) < parent.val then
              4
            else
              4 - 1)
      · rw [if_pos hb, normalized_bond_zm] at hℓ
        exact Or.inl (Option.some.inj hℓ).symm
      · rw [if_neg hb] at hℓ
        change (none : Option String) = some ℓ at hℓ
        cases hℓ

  · /- `root`: side 4 is never the side-5 launch.  It is either the parent,
       one selected child, or blank.  In particular `tag` is never unfolded. -/
    change Option.map Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.root parent mask tag Tile.Checker.TreeStock.zm) = some ℓ at hℓ
    simp only [Tile.Construction.Family.Seed.root, source_tile_zm] at hℓ
    simp only [fin4_nat] at hℓ

    have h45 : (4 : Nat) ≠ 5 := by decide
    rw [if_neg h45] at hℓ

    by_cases hp : parent.val = 4
    · rw [if_pos hp.symm, hp, normalized_bond_zp] at hℓ
      exact Or.inr (Option.some.inj hℓ).symm
    · rw [if_neg (Ne.symm hp)] at hℓ
      by_cases hb :
          Nat.testBit mask.val
            (if (4 : Nat) < parent.val then
              4
            else
              4 - 1)
      · rw [if_pos hb, normalized_bond_zm] at hℓ
        exact Or.inl (Option.some.inj hℓ).symm
      · rw [if_neg hb] at hℓ
        change (none : Option String) = some ℓ at hℓ
        cases hℓ

  · /- `centre`: the downward bit is either present with `bond 4`, or blank. -/
    change Option.map Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.centre mask Tile.Checker.TreeStock.zm) = some ℓ at hℓ
    simp only [Tile.Construction.Family.Seed.centre, source_tile_zm] at hℓ
    simp only [fin4_nat] at hℓ

    by_cases hb : Nat.testBit (mask.val + 1) (4 : Nat)
    · rw [if_pos hb, normalized_bond_zm] at hℓ
      exact Or.inl (Option.some.inj hℓ).symm
    · rw [if_neg hb] at hℓ
      change (none : Option String) = some ℓ at hℓ
      cases hℓ

/-- The installed source SEED family never presents a runtime launch label
downward. Its only possible downward labels are these two private bonds. -/
theorem seedFamily_zm_label (τ : TileType 3 (GluePort String))
    (hτ : τ ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) (ℓ : String)
    (hℓ : τ Tile.Checker.TreeStock.zm = some ℓ) :
    ℓ = "SEED:zm" ∨ ℓ = "SEED:zp" := by
  rw [Tile.Construction.Family.SeedFrozenRoots.seedFamily,
      Tile.Construction.Family.Family.stock_union] at hτ
  rcases Finset.mem_union.mp hτ with hτ | hτ
  · rw [Tile.Construction.Family.Seed.seedFamily_eq] at hτ
    rcases Tile.Construction.Family.Family.mem_stock.mp hτ with ⟨i, rfl⟩
    exact source_zm_label i ℓ hℓ
  · change τ ∈ ([Tile.Construction.Family.SeedFrozenRoots.tdnRoot 0,
      Tile.Construction.Family.SeedFrozenRoots.tdnRoot 1,
      Tile.Construction.Family.SeedFrozenRoots.oddRoot 0,
          Tile.Construction.Family.SeedFrozenRoots.oddRoot 1].toFinset) at hτ
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl | rfl
    all_goals
      change some "SEED:zm" = some ℓ at hℓ
      exact Or.inl (Option.some.inj hℓ).symm

end Tile.Construction.Seed.A7SeedStatic



end

-- source: Tile.Construction.Seed.RootedNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation

section Presenter

variable {SL : Type} [DecidableEq SL]

end Presenter

section Exposure

open Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry dirOf dirIndex decodePort seedManifest cellPos colCell colTemplate gateCell)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile)

open Tile.Construction.Seed.MacroSeedCensus (pos lanePath laneX laneY trunk)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (centreRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headFix tdnTemplates headEntry)

open Tile.Construction.Seed.MacroSeedValid

end Exposure

section NativePorts

open Tile.Construction.Seed.MacroSeedValid

section SeedEq

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

end SeedEq

/-- No frame suffix contains the byte `n`. -/
theorem suffix_no_n : ∀ j : Fin 4, 'n' ∉ (Tile.Construction.Frames.Frozen.suffix j).toList := by
    decide

/-- A frame suffix does not create the namespace byte. -/
theorem char7_of_label (j : Fin 4) (a : String)
    (h : (Tile.Construction.Frames.Frozen.label j a).toList[7]? = some 'n') : a.toList[7]? =
        some 'n' := by
  unfold Tile.Construction.Frames.Frozen.label at h
  rw [String.toList_append] at h
  by_cases hl : 7 < a.toList.length
  · rwa [List.getElem?_append_left hl] at h
  · rw [List.getElem?_append_right (by omega)] at h
    exact absurd (List.mem_of_getElem? h) (suffix_no_n j)

/-- A type whose `−z` label has the north namespace byte is not in `seedClosure`. -/
theorem not_seedClosure_of_zDown (u : TileType 3 (GluePort String)) (ℓ : String)
    (hu : u Tile.Construction.Seed.Rooted.zDown = some ℓ)
        (hc : ℓ.toList[7]? = some 'n') : ¬ seedClosure u := by
  rintro (hs | ⟨j, hd⟩)
  · rcases Tile.Construction.Seed.A7SeedStatic.seedFamily_zm_label u hs _ hu with h | h
    · rw [h] at hc; exact absurd hc (by decide)
    · rw [h] at hc; exact absurd hc (by decide)
  · change u ∈ (Tile.Construction.Labels.DRPString.frame j).stock at hd
    have hm : (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow j.val)).symm Tile.Construction.Seed.Rooted.zDown =
        Tile.Checker.TreeStock.zm := by
      fin_cases j <;> rfl
    rcases (Tile.Construction.Labels.DRPString.mem_stock_frame_iff j u).mp hd with ⟨i, -, rfl⟩ | rfl
    · rw [Tile.Construction.Frames.Frozen.tile_apply, hm] at hu
      obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp hu
      have hp := Tile.Construction.Prefix.PrefixLo3DRPRoleSeparation.raw_zm_private i
      rw [ha] at hp
      exact hp (char7_of_label j a (by rw [hal]; exact hc))
    · rw [Tile.Construction.Frames.Frozen.tile_apply, hm] at hu
      obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp hu
      have hp := Tile.Construction.Prefix.PrefixLo3DRPRoleSeparation.repaired_zm_private
      rw [ha] at hp
      exact hp (char7_of_label j a (by rw [hal]; exact hc))

end NativePorts

section ItemTwo

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Census

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Census

end ItemTwo

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

open Tile.Construction.Prefix.Stitch in
theorem q6eStitch_source_prefix (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.sourceAllows e l) :
    (∃ rest, l = "c43-r1-r" ++ rest) ∨ (∃ rest, l = "c43-r1-Q" ++ rest) := by
  have hQsplit : "c43-r1-Q6SER-working-reset-even[" =
      "c43-r1-Q" ++ "6SER-working-reset-even[" := by decide
  have hret : "c43-r1-Q6SER-direct-return-even[" =
      "c43-r1-Q" ++ "6SER-direct-return-even[" := by decide
  have hrw : ∀ x : String, namespaceReset x = "c43-r1-Q" ++
      ("6SER-working-reset-even[" ++ (x ++ "]")) := by
    intro x
    unfold namespaceReset
    rw [hQsplit]
    simp only [String.append_assoc]
  have hfirst : ∀ p : ResetPhase, (∃ rest, firstLabel p = "c43-r1-r" ++ rest) ∨
      (∃ rest, firstLabel p = "c43-r1-Q" ++ rest) := by
    intro p
    cases p with
    | tail => exact Or.inl ⟨"eset-start[e,Q6SER-complete]", by decide⟩
    | lowerFirst => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | lowerMiddle => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | west => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | head => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
  have hfinal : ∀ p : ResetPhase, (∃ rest, finalLabel p = "c43-r1-r" ++ rest) ∨
      (∃ rest, finalLabel p = "c43-r1-Q" ++ rest) := by
    intro p
    cases p with
    | tail => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerFirst => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerMiddle => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | west => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | head =>
      exact Or.inr ⟨"6SER-direct-return-even[from-head]", by unfold finalLabel; decide⟩
  have hedge : ∀ (p : ResetPhase) (k : Nat),
      ∃ rest, edge p k = "c43-r1-Q" ++ rest := by
    intro p k
    refine ⟨"6SER-working-reset-even[" ++
        (("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString k ++ "]") ++ "]"), ?_⟩
    unfold Tile.Construction.Prefix.Stitch.edge
    exact hrw _
  rcases h with ⟨p, i, hr⟩ | ⟨b, hr⟩ | ⟨r, hr⟩ | hr
  · have hmem : l = (if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
        l = edge p i.val ∨ l = finalLabel p := by
      unfold resetTile at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · by_cases h0 : i.val = 0
      · rw [if_pos h0] at hmem
        rcases hfirst p with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
        · exact Or.inl ⟨rest, hmem.trans hrest⟩
        · exact Or.inr ⟨rest, hmem.trans hrest⟩
      · rw [if_neg h0] at hmem
        obtain ⟨rest, hrest⟩ := hedge p (i.val - 1)
        exact Or.inr ⟨rest, hmem.trans hrest⟩
    · obtain ⟨rest, hrest⟩ := hedge p i.val
      exact Or.inr ⟨rest, hmem.trans hrest⟩
    · rcases hfinal p with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
  · have hmem : l = namespaceReset
        (if b then "c43-r1-reset-tail-fork[e]" else "c43-r1-reset-arrive[e]") ∨
        l = firstLabel (if b then .lowerFirst else .lowerMiddle) ∨ l = firstLabel .head := by
      unfold resetFork at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · exact Or.inr ⟨_, hmem.trans (hrw _)⟩
    · rcases hfirst (if b then .lowerFirst else .lowerMiddle) with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
    · rcases hfirst .head with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
  · unfold Tile.Construction.Prefix.Return.evenFaces Tile.Construction.Prefix.Return.facesWith at hr
    obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hr
    apply Or.inr
    have hQ6RET : "c43-r1-Q6RET-even[" = "c43-r1-Q" ++ "6RET-even[" := by decide
    cases p with
    | fromHead => exact ⟨"6SER-direct-return-even[from-head]", by rw [← hp]; decide⟩
    | toQ0 => exact ⟨"6SER-direct-return-even[to-q0]", by rw [← hp]; decide⟩
    | entrance i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.entrance i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | middle i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.middle i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | terminal i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.terminal i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | forkIn =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .forkIn ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | continuePort =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .continuePort ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | stopPort =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .stopPort ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
  · unfold capReentry at hr
    split_ifs at hr with h1 h2 <;> simp only [Option.some.injEq] at hr
    · exact Or.inr ⟨"6SER-direct-return-even[to-q0]", by rw [← hr]; decide⟩
    · exact Or.inr ⟨"6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]", by rw [← hr]; decide⟩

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

/-- Every face label of a `repairTile?`-built family is `repairName k` for
some source index `k`. -/
theorem repairList_exists_k (L : List (Fin 305)) :
    (Tile.Construction.Family.Family.ofList (L.filterMap
        Tile.Construction.Return.SourceDecomposition.repairTile?)).FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = Tile.Construction.Return.SourceDecomposition.repairName
          k) := by
  intro i e l h
  have hmem : (Tile.Construction.Family.Family.ofList
      (L.filterMap Tile.Construction.Return.SourceDecomposition.repairTile?)).gen i ∈
      (Tile.Construction.Family.Family.ofList (L.filterMap
          Tile.Construction.Return.SourceDecomposition.repairTile?)).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset, List.mem_filterMap] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  rw [show Tile.Construction.Return.SourceDecomposition.repairTile? j =
      (Tile.Construction.Return.SourceDecomposition.sourceTile? j).map
          (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName)
      from rfl, Option.map_eq_some_iff] at hj
  obtain ⟨t0, _, hteq⟩ := hj
  rw [← hteq, GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk.symm⟩

theorem faceLabelsIn_restrict {F : Tile.Construction.Family.Family String} {p : F.Index → Prop}
    [DecidablePred p]
    {P : Direction 3 → String → Prop} (hF : F.FaceLabelsIn P) :
    (F.restrict p).FaceLabelsIn P := by
  intro i e l h
  exact hF i.1 e l h

theorem faceLabelsIn_union {F G : Tile.Construction.Family.Family String}
    {P : Direction 3 → String → Prop}
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn P) :
    (F.union G).FaceLabelsIn P := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

/-- Every face label of `repair194` is `repairName k` for some source index
`k` (not sealed to `¬ XLabel`, so the fact can still be carried through one
more `.replace`/`Tile.Construction.Frames.Frozen` wrap). -/
theorem repair194_exists_k :
    Tile.Construction.Return.SourceDecomposition.repair194.FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = Tile.Construction.Return.SourceDecomposition.repairName
          k) := by
  refine faceLabelsIn_union (faceLabelsIn_union ?_ (repairList_exists_k _))
    (repairList_exists_k _)
  exact faceLabelsIn_restrict
      (repairList_exists_k Tile.Construction.Return.RoleData.walk11Continuation)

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

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

theorem Pre.lit {P ℓ : String} (h : P.toList <+: ℓ.toList) : Pre P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem Pre.append {P ℓ : String} (h : Pre P ℓ) (x : String) : Pre P (ℓ ++ x) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ x, String.append_assoc ..⟩

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

/-- Every source FAN spelling lies in the `FAN0` or the `BF0` namespace. -/
theorem fan_spell_pre (g : Label) :
    Pre "c43-r1-FAN0" (spell g) ∨ Pre "c43-r1-BF0" (spell g) := by
  cases g with
  | north g =>
    left; cases g <;> (dsimp only [spell, northPortSpell, northBase]; try simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | guide p s g => left; cases g <;> (dsimp only [spell, guidePortSpell]; try
                                      simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | excursion p s b g => left; cases g <;> (dsimp only [spell, excursionPortSpell]; try
                                              simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | resetStart p k => left; (dsimp only [spell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | west p g => left; cases g <;> (dsimp only [spell, westPortSpell]; try simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | route p g => left; cases g <;> (dsimp only [spell, routePortSpell]; try
                                      simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | gateWire p k => left; (dsimp only [spell, gateWireSpell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | bfLaunch p => right; (dsimp only [spell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | bfReaderStart p => right; (dsimp only [spell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

/-- Under the codebook certificate, every side-zero spelling the station
parser returns is in a CBP-native class. -/
theorem cbp_native_class (hcb : CBPCodebookNamespaced) (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (x : String)
    (h : nativeSpell? odd l = some x) : CBPNative x := by
  cases htpl : (if odd then oddTemplates else evenTemplates)[l.1]? with
  | none =>
    simp only [nativeSpell?, htpl] at h
    split at h
    · exact hcb.2 odd _ x h
    · contradiction
  | some t =>
    obtain ⟨arity, keyMode, template⟩ := t
    have ht := hcb.1 odd l.1 (arity, keyMode, template) htpl
    simp only [nativeSpell?, htpl] at h
    generalize (if keyMode then keyNames else stationNames) = names at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst x
      exact Or.inl ht
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst x
      exact Or.inl (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
      simp only [Option.pure_def, Option.some.injEq] at hy
      subst x
      exact Or.inl (cbp_fill_pre _ arg' "{1}" (Or.inr rfl)
        (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht))
    · contradiction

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

-- source: Tile.Construction.Family.AlphabetPresenter
section

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel replace_keep replace_hit NoStartIn)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

theorem prefix_append_str (p r : String) : p.toList <+: (p ++ r).toList := by
  rw [String.toList_append]
  exact List.prefix_append _ _

/-- **Every `ZLabel` begins with one of the four literals of `zStems`.** -/
theorem ZLabel_pre (ℓ : String) (h : ZLabel ℓ) : ∃ q ∈ zStems, q.toList <+: ℓ.toList := by
  rcases h with (hs | ⟨out, rfl⟩) | ⟨j, rfl | rfl⟩
  · refine ⟨"SEED:", by simp [zStems], ?_⟩
    unfold seedLabel at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact ⟨"c43-r1-DRP:", by simp [zStems], prefix_append_str _ _⟩
  · exact ⟨_, by simp [zStems], prefix_append_str _ _⟩
  · exact ⟨_, by simp [zStems], prefix_append_str _ _⟩

theorem not_ZLabel_of_zsep {p rest : String} (hp : ZSep p) : ¬ ZLabel (p ++ rest) := by
  intro h
  obtain ⟨q, hq, hpre⟩ := ZLabel_pre _ h
  have h2 : p.toList <+: (p ++ rest).toList := prefix_append_str _ _
  rcases List.prefix_or_prefix_of_prefix hpre h2 with h' | h'
  · exact (hp q hq).1 h'
  · exact (hp q hq).2 h'

theorem ZStem.lit {ℓ : String} (h : ZSep ℓ) : ZStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem ZStem.append {ℓ : String} (h : ZStem ℓ) (x : String) : ZStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem ZStem.not_ZLabel {ℓ : String} (h : ZStem ℓ) : ¬ ZLabel ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_ZLabel_of_zsep hp

/-- A frame suffix keeps a stem. -/
theorem ZStem.label {s : String} (h : ZStem s) (j : Fin 4) :
    ZStem (Tile.Construction.Frames.Frozen.label j s) :=
  h.append _

set_option backward.isDefEq.respectTransparency false in
/-- **`.fup`**: every face is `c43-r1-F…` (`fup_labelName_prefix`), and `c43-r1-F` separates. -/
theorem fup_noZFace (side : Fin 4) : NoZFace (r5Inventory.family (.fup side)) := by
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn (fun _ ℓ => ¬ ZLabel ℓ)
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  rw [hl']
  exact not_ZLabel_of_zsep (by decide)

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

/-- Every side-renamed FAN label begins with `c43-r1-F` or `c43-r1-B`. -/
theorem fan_labelName_zstem (side : Fin 4) (g : Label) :
    ZStem (Tile.Construction.Passes.Fan.String.labelName side g) := by
  unfold Tile.Construction.Passes.Fan.String.labelName Tile.Construction.Passes.Fan.String.sideSpell
  rcases Tile.Construction.Seed.RootedNative.fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h0 : spell g = "c43-r1-" ++ ("FAN0" ++ r) := by
      rw [hr, ← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("FAN" ++ toString side.val ++ t1) =
        "c43-r1-F" ++ ("AN" ++ toString side.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-F" ("AN" ++ toString side.val ++ t1) "BF0"
      ("BF" ++ toString side.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · rw [hr]
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-BF0" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-BF0" ++ t1 = "c43-r1-" ++ ("BF0" ++ t1) := by
      rw [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" t1 "BF0" ("BF" ++ toString side.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("BF" ++ toString side.val ++ t2) =
        "c43-r1-B" ++ ("F" ++ toString side.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩

/-- **`.fan`**: no face carries a `ZLabel`. -/
theorem fan_noZFace (side : Fin 4) : NoZFace (r5Inventory.family (.fan side)) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
    ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
      (Tile.Construction.Passes.Fan.String.labelName side) = some s at hs
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hs
  subst hl hg
  exact ((fan_labelName_zstem side g).label _).not_ZLabel

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft cbp_native_class)

theorem lit_two_replace_z (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : ZSep L) :
    ZStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem cbp_sideSpell_zstem (d : Fin 4) (x : String) (hx : CBPNative x) :
    ZStem (sideSpell d x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    exact lit_two_replace_z _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem cbp_invalid_zstem (d : Fin 4) (n : Nat) :
    ZStem (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

theorem cbp_spell_zstem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) :
    ZStem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_zstem d l.2.1
  | some x => exact cbp_sideSpell_zstem d x (cbp_native_class hcb l.1 l.2 x h)

/-- Keyed-return branch: `c43-r1-BFk:`/`c43-r1-FUPk:` stems, and the `bterm` launch
`…lo[q,q:kLFT1.H,3]]]`, separated from `tdnLaunch`/`portLabel` inside the key. -/
theorem cbp_route_zstem (d : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    ZStem (Tile.Construction.Family.SelectKeyedRoute.spell d parity key p) := by
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key
    case bterm =>
      cases parity <;>
        exact ZStem.lit (by
          simp only [Tile.Construction.Family.SelectKeyedRoute.parityName]; decide)
    all_goals
      simp only [Tile.Construction.Seed.RootedNative.str_toString, ← String.append_assoc]
      ((repeat (first | exact ZStem.lit (by decide) | apply ZStem.append)))
  all_goals
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Seed.RootedNative.str_toString]
    ((repeat (first | exact ZStem.lit (by decide) | apply ZStem.append)))

/-- **`.cbp` (SELECT)**: no face carries a `ZLabel`, given the codebook certificate. -/
theorem cbp_noZFace (hcb : CBPCodebookNamespaced) (side : Fin 4) :
    NoZFace (r5Inventory.family (.cbp side)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e l h
  subst hl
  apply ZStem.not_ZLabel
  apply ZStem.label
  rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
  · exact cbp_spell_zstem hcb side g
  · exact cbp_route_zstem side parity key p

end CBP

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A separated label is never a framed Q6SER port.** -/
theorem Stem.not_port {ℓ : String} (h : Stem ℓ) (k : Fin 4) :
    ℓ ≠ Tile.Construction.Frames.Frozen.label k Tile.Construction.Labels.DRPString.portLabel := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro he
  have hp : p.toList <+: (p ++ rest).toList := prefix_append_str _ _
  have hq : Tile.Construction.Labels.DRPString.portLabel.toList <+: (p ++ rest).toList := by
    rw [he]; exact prefix_append_str _ _
  rcases List.prefix_or_prefix_of_prefix hp hq with h' | h'
  · exact h1 h'
  · exact h2 h'

section Lo

end Lo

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

section F

open Tile.Construction.Family.F0TaggedCore

end F

end NP

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Seed.RootedNative (seedClosure)

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end Z10BT

/-- **`.q6eStitch`**: every face begins `c43-r1-r` or `c43-r1-Q`, both `ZSep`. -/
theorem q6eStitch_noZFace (j : Fin 4) : NoZFace (r5Inventory.family (.q6eStitch j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rw [hl, Tile.Construction.Frames.Frozen.label]
  rcases Tile.Construction.Seed.RootedNative.q6eStitch_source_prefix _ s hs with
      ⟨rest, rfl⟩ | ⟨rest, rfl⟩
  · exact (((ZStem.lit (by decide : ZSep "c43-r1-r")).append rest).append _).not_ZLabel
  · exact (((ZStem.lit (by decide : ZSep "c43-r1-Q")).append rest).append _).not_ZLabel

/-- The literal stems of the structural Q6E source separate from `ZLabel`. -/
theorem q6eStems_zsep : ∀ p ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
    ZSep (String.ofList p) := by decide

set_option linter.unusedVariables false in
/-- **`.q6e` has no `ZLabel` face**, every frame: every face label of the structural
`Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` begins with a stem of
`Tile.Construction.Prefix.EvenSourceLabels.stemsC`.  The codebook argument `hcb` of the former
literal family is no longer read. -/
theorem q6e_noZFace (hcb : Q6ECodebookZStem) (j : Fin 4) :
    NoZFace (r5Inventory.family (.q6e j)) := by
  intro i e l h
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some l at h
  obtain ⟨p, hp, rest, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e l h
  exact ((ZStem.lit (q6eStems_zsep p hp)).append rest).not_ZLabel

end Tile.Construction.Family.AlphabetPresenter



end

-- source: Tile.Construction.Prefix.ReaderCensus
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderCensus

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory (r5Inventory Fam)

open Tile.Construction.Family.AlphabetPresenter (NoZFace)

open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep)

theorem owns_of_free {j : Fin 4} {F : Tile.Construction.Family.Family String} (h : ZmFree j F) :
    Owns j F := by
  intro t ht he
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact absurd rfl (h i _ he)

/-- A family whose `−z` labels are stems is free. -/
theorem free_of_stem {j : Fin 4} {F : Tile.Construction.Family.Family String}
    (h : ∀ (i : F.Index) (l : String), F.gen i zm = some l → Stem l) : ZmFree j F :=
  fun i l hl => (h i l hl).not_port j

/-- A family with no `ZLabel` on any face is free: the target is a `ZLabel`. -/
theorem free_of_noZFace {j : Fin 4} {F : Tile.Construction.Family.Family String} (h : NoZFace F) :
    ZmFree j F := by
  intro i l hl he
  exact h i zm l hl (he ▸ Or.inr ⟨j, Or.inr rfl⟩)

/-- Frames turn about the `z` axis. -/
theorem rot_zm (j : Fin 4) : (Tile.Construction.Family.FrameAction.dirPerm
    (Tile.Construction.Native.QT.rhoPow j.val)).symm zm = zm := by
  fin_cases j <;> rfl

theorem portLabel_endsBr : EndsBr Tile.Construction.Labels.DRPString.portLabel := by decide

theorem label_last (k : Fin 4) (a : String) :
    (Tile.Construction.Frames.Frozen.label k a).toList.getLast? =
      (Tile.Construction.Frames.Frozen.suffix k).toList.getLast?.or a.toList.getLast? := by
  rw [Tile.Construction.Frames.Frozen.label, String.toList_append, List.getLast?_append]

/-- **Frame separation.**  Two framed labels whose sources end in `]` agree only in one frame
and with one source: the last character of a framed label is the frame digit or `]`. -/
theorem cross {k j : Fin 4} {a b : String} (ha : EndsBr a) (hb : EndsBr b)
    (h : Tile.Construction.Frames.Frozen.label k a = Tile.Construction.Frames.Frozen.label j b) :
        k = j ∧ a = b := by
  by_cases hkj : k = j
  · subst hkj
    exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective k h⟩
  · exfalso
    have hl := congrArg (fun s : String => s.toList.getLast?) h
    simp only [label_last] at hl
    unfold EndsBr at ha hb
    rw [ha, hb] at hl
    revert hl hkj
    fin_cases k <;> fin_cases j <;> decide

/-- The target has the north namespace byte. -/
theorem tgt_char7 (j : Fin 4) : (tgt j).toList[7]? = some 'n' := by
  fin_cases j <;> decide

theorem owns_of_blank {j : Fin 4} {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, t zm = none) :
    Owns j F := by
  intro t ht he
  rw [h t ht] at he
  cases he

theorem bgate_owns (j k : Fin 4) : Owns j (r5Inventory.family (.bgate k)) := by
  apply owns_of_blank
  intro t ht
  by_cases hk : k.val = 0
  · have hk' : k = 0 := Fin.ext hk
    subst k
    change t ∈ Tile.Construction.Family.FamiliesSmall.bgateFamily.stock at ht
    simp only [Tile.Construction.Family.FamiliesSmall.bgateFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    rfl
  · change t ∈ (if k.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
        else Tile.Construction.Frames.FrozenBgate.family k).stock at ht
    rw [if_neg hk, Tile.Construction.Frames.FrozenBgate.stock_family, Finset.mem_singleton] at ht
    subst t
    exact Tile.Construction.Prefix.Lo3ForeignBoundary.bgate_blank k

theorem bgateSide_owns (j side k : Fin 4) : Owns j (r5Inventory.family (.bgateSide side k)) := by
  apply owns_of_blank
  intro t ht
  change t ∈ (Tile.Construction.Frames.FrozenBgateSides.family side k).stock at ht
  rw [Tile.Construction.Frames.FrozenBgateSides.stock_family, Finset.mem_singleton] at ht
  subst t
  exact Tile.Construction.Prefix.Lo3ForeignBoundary.bgateSide_blank side k

theorem originGate_owns (j k : Fin 4) : Owns j (r5Inventory.family (.originGate k)) := by
  apply owns_of_blank
  intro t ht
  change t ∈ (Tile.Construction.Family.OriginE.gate k).stock at ht
  simp only [Tile.Construction.Family.OriginE.gate, Tile.Construction.Family.Family.stock_ofList,
      List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  subst t
  exact Tile.Construction.Prefix.Lo3ForeignBoundary.originGate_blank k

theorem originSeal_owns (j k : Fin 4) : Owns j (r5Inventory.family (.originSeal k)) := by
  apply owns_of_blank
  intro t ht
  change t ∈ (Tile.Construction.Family.OriginE.sealFamily k).stock at ht
  simp only [Tile.Construction.Family.OriginE.sealFamily,
      Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  subst t
  exact Tile.Construction.Prefix.Lo3ForeignBoundary.originSeal_blank k

theorem seed_owns (j : Fin 4) : Owns j (r5Inventory.family .seed) := by
  intro t ht he
  exact (Tile.Construction.Seed.RootedNative.not_seedClosure_of_zDown t _ he (tgt_char7 j)
      (Or.inl ht)).elim

theorem drp_owns (j k : Fin 4) : Owns j (r5Inventory.family (.drp k)) := by
  intro t ht he
  exact (Tile.Construction.Seed.RootedNative.not_seedClosure_of_zDown t _ he (tgt_char7 j)
    (Or.inr ⟨k, ht⟩)).elim

theorem fup_owns (j side : Fin 4) : Owns j (r5Inventory.family (.fup side)) :=
  owns_of_free (free_of_noZFace (Tile.Construction.Family.AlphabetPresenter.fup_noZFace side))

theorem fan_owns (j side : Fin 4) : Owns j (r5Inventory.family (.fan side)) :=
  owns_of_free (free_of_noZFace (Tile.Construction.Family.AlphabetPresenter.fan_noZFace side))

theorem q6eStitch_owns (j k : Fin 4) : Owns j (r5Inventory.family (.q6eStitch k)) :=
  owns_of_free (free_of_noZFace (Tile.Construction.Family.AlphabetPresenter.q6eStitch_noZFace k))

theorem cbp_owns (hcb : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced)
    (j side : Fin 4) :
    Owns j (r5Inventory.family (.cbp side)) :=
  owns_of_free (free_of_noZFace (Tile.Construction.Family.AlphabetPresenter.cbp_noZFace hcb side))

theorem q6e_owns (hq : Tile.Construction.Family.AlphabetPresenter.Q6ECodebookZStem) (j k : Fin 4) :
    Owns j (r5Inventory.family (.q6e k)) :=
  owns_of_free (free_of_noZFace (Tile.Construction.Family.AlphabetPresenter.q6e_noZFace hq k))

theorem stem_lit {p : String} (h : Tile.Construction.Family.AlphabetPresenter.NP.Sep p)
    (rest : String) :
    Stem (p ++ rest) :=
  (Tile.Construction.Family.AlphabetPresenter.NP.Stem.lit h).append rest

theorem cdprime_owns (j k : Fin 4) : Owns j (r5Inventory.family (.cdprime k)) := by
  apply owns_of_free
  apply free_of_stem
  intro i l h
  change Tile.Construction.Frames.Frozen.tile k (Tile.Construction.Labels.CDprimeString.base.gen i)
      zm = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨x, hs, hl⟩ := Option.map_eq_some_iff.mp h
  change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
  obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x
      hs
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
  have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix k) := by
    rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
  rw [hl']
  exact stem_lit (by decide) _

theorem leg_prefix (hleg : LegKeysWord) (i : Tile.Construction.Family.FamiliesSmall.legFamily.Index)
    (e : Direction 3)
    (l : String) (h : Tile.Construction.Family.FamiliesSmall.legFamily.gen i e = some l) :
    ∃ rest, l = "c43-word-" ++ rest := by
  have hmem : Tile.Construction.Family.FamiliesSmall.legFamily.gen i ∈
      Tile.Construction.Family.FamiliesSmall.legKeys := by
    have hm := Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Family.FamiliesSmall.legFamily i
    unfold Tile.Construction.Family.FamiliesSmall.legFamily at hm
    rwa [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset] at hm
  have htake := hleg _ hmem e l h
  refine ⟨String.ofList (l.toList.drop 9), ?_⟩
  calc l = String.ofList l.toList := (String.ofList_toList).symm
    _ = String.ofList (l.toList.take 9 ++ l.toList.drop 9) := by rw [List.take_append_drop]
    _ = String.ofList (l.toList.take 9) ++ String.ofList (l.toList.drop 9) :=
        String.ofList_append
    _ = "c43-word-" ++ String.ofList (l.toList.drop 9) := by rw [htake, String.ofList_toList]

theorem leg_owns (hleg : LegKeysWord) (j k : Fin 4) : Owns j (r5Inventory.family (.leg k)) := by
  change Owns j (if k.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .leg k)
  by_cases hk : k.val = 0
  · rw [if_pos hk]
    apply owns_of_free
    apply free_of_stem
    intro i l h
    obtain ⟨rest, hrest⟩ := leg_prefix hleg i zm l h
    rw [hrest]
    exact stem_lit (by decide) _
  · rw [if_neg hk]
    apply owns_of_free
    apply free_of_stem
    intro i l h
    change Tile.Construction.Frames.Frozen.tile k
        (Tile.Construction.Family.FamiliesSmall.legFamily.gen i) zm = some l at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    obtain ⟨x, hs, hl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rest, hrest⟩ := leg_prefix hleg i _ x hs
    rw [← hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact stem_lit (by decide) _

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_owns (j k : Fin 4) : Owns j (r5Inventory.family (.originProbeRace k)) := by
  change Owns j (Tile.Construction.Family.OriginE.probeRace k)
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  apply owns_of_free
  apply free_of_stem
  intro i l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if k.val = 0 then "" else "@F" ++ toString k.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  rw [hl']
  exact stem_lit (by decide) _

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_owns (j k : Fin 4) : Owns j (r5Inventory.family (.originRetCd k)) := by
  change Owns j (Tile.Construction.Family.OriginE.retCd k)
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  apply owns_of_free
  apply free_of_stem
  intro i l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if k.val = 0 then "" else "@F" ++ toString k.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  rw [hl']
  exact stem_lit (by decide) _

section Race

open Tile.Construction.Race.Race55Source

theorem port_not_launch {r : Role} {d : Direction 3} {b : BaseLabel} (hp : Port r d b)
    (hd : d = Tile.Checker.TreeStock.zm) (p : Bool) : b ≠ .launchNorth p := by
  intro hb
  cases hp with
  | forkLaunch q => exact absurd hd (by decide)
  | apexIn q k => unfold aInLabel at hb; split at hb <;> cases hb
  | apexOut q k => unfold aOutLabel at hb; split at hb <;> cases hb
  | startIn k => unfold sInLabel at hb; split at hb <;> cases hb
  | startOut k => unfold sOutLabel at hb; split at hb <;> cases hb
  | _ => cases hb

theorem race_base_stem (b : BaseLabel) (hb : ∀ p, b ≠ .launchNorth p) :
    Stem (baseSpell b) := by
  have hrlab : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.rlab fam args =
        "c43-r1-" ++ fam ++ "[" ++ (String.intercalate "," args ++ "]") := by
    intro fam args
    simp [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
        String.append_assoc]
  have hch : ∀ (c : Tile.Construction.Labels.SourceSpell.ChainFamily) (k : Nat),
      Tile.Construction.Labels.SourceSpell.chain c k = "c43-r1-ret[" ++
          (c.tupleText ++ "," ++ toString k ++ "]") := by
    intro c k
    unfold Tile.Construction.Labels.SourceSpell.chain
    rw [hrlab]
    show "c43-r1-" ++ "ret" ++ "[" ++ (c.tupleText ++ "," ++ toString k ++ "]") = _
    simp only [String.append_assoc]
    rfl
  cases b with
  | launchNorth p => exact absurd rfl (hb p)
  | guideFork p =>
    exact ⟨"c43-r1-guide-fork[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | resetTerminal p =>
    exact ⟨"c43-r1-reset-start[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | apexEdge p k =>
    exact ⟨"c43-r1-edge[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | centre =>
    exact ⟨"c43-r1-R5-centre-port[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | climb =>
    exact ⟨"c43-r1-win-climb[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | startEdge k =>
    refine ⟨"c43-r1-ret[('start',)", "," ++ toString k.val ++ "]", by decide, ?_⟩
    simp only [baseSpell, hch, String.append_assoc]
    rfl
  | aEntry =>
    exact ⟨"c43-r1-ret[A,entry]", "", by decide, by simp only [baseSpell]; decide⟩
  | ainEdge0 =>
    refine ⟨"c43-r1-ret[('Ain',)", "," ++ toString 0 ++ "]", by decide, ?_⟩
    simp only [baseSpell, hch, String.append_assoc]
    rfl

end Race

theorem race55_owns (j k : Fin 4) : Owns j (r5Inventory.family (.race55 k)) := by
  apply owns_of_free
  apply free_of_stem
  intro i l h
  obtain ⟨g, ⟨r, hr⟩, hl⟩ := Tile.Construction.Labels.LabelOwnershipRace55.installed_sound k i zm l
      h
  have hz : (Tile.Construction.Race.Race55Source.rot g.1).symm
      ((Tile.Construction.Race.Race55Source.rot k).symm zm) = zm := by
    rw [rot_zm, rot_zm]
  rw [hz] at hr
  have hs : Stem (Tile.Construction.Race.Race55Source.spell g) := by
    unfold Tile.Construction.Race.Race55Source.spell Tile.Construction.Labels.SourceSpell.side
        Tile.Construction.Labels.SourceSpell.suffix
    exact (race_base_stem g.2 (port_not_launch hr rfl)).append _
  rw [← hl]
  exact hs.append _

section Ret

open Tile.Construction.Return.Source

/-- One-character stem that cannot start an occurrence of `c43-r1-RET:`. -/
theorem noStart1 (c : String) (hc : c.toByteArray.size = 1)
    (h0 : c.toByteArray[0]? ≠ ("c43-r1-RET:" : String).toByteArray[0]?) :
    Tile.Construction.Return.RetReplacePrefix.NoStartIn c "c43-r1-RET:" := by
  intro q hq
  have hq0 : q = 0 := by omega
  subst hq0
  exact ⟨0, by decide, by omega, by simpa using h0⟩

theorem HStem.stem {s : String} (h : HStem s) : Stem s := by
  obtain ⟨p, rest, hp, -, rfl⟩ := h
  exact stem_lit hp rest

theorem HStem.append {s : String} (h : HStem s) (x : String) : HStem (s ++ x) := by
  obtain ⟨p, rest, hp, hh, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, hh, String.append_assoc ..⟩

/-- The driver tag is renamed to `c43-r1-` followed by the untouched first payload byte. -/
theorem strip_ret (c tail : String) (hc : c.toByteArray.size = 1)
    (h0 : c.toByteArray[0]? ≠ ("c43-r1-RET:" : String).toByteArray[0]?)
    (hne : "c43-r1-RET:" ++ (c ++ tail) ≠ "c43-r1-PRB:win-climb[in]") :
    ∃ rest, Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ (c ++ tail)) =
      ("c43-r1-" ++ c) ++ rest := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg hne]
  obtain ⟨rest, hr⟩ := Tile.Construction.Return.RetReplacePrefix.replace_hit_keep "c43-r1-RET:" c
      tail "c43-r1-"
    (by decide) (noStart1 c hc h0)
  exact ⟨rest, by rw [hr, String.append_assoc]⟩

theorem ret_ne_prb (x : String) : "c43-r1-RET:" ++ x ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hc := congrArg (fun s : String => s.toList[7]?) he
  simp only [String.toList_append] at hc
  rw [List.getElem?_append_left (by decide)] at hc
  exact absurd hc (by decide)

/-- **Every stripped RET source label is an `HStem`.** -/
theorem strip_hstem (a : SourceLabel) :
    HStem (Tile.Construction.Return.SourceDecomposition.stripDriver a.spell) := by
  cases a with
  | prbClimb =>
    refine ⟨"c43-r1-w", "in-climb[in]", by decide, by decide, ?_⟩
    simp only [SourceLabel.spell, Tile.Construction.Return.SourceDecomposition.stripDriver, if_pos]
    decide
  | retWire body =>
    have he : SourceLabel.spell (.retWire body) = "c43-r1-RET:" ++
        ("r" ++ ("et[" ++ (body ++ "]"))) := by
      simp only [SourceLabel.spell, ← String.append_assoc]
      rfl
    rw [he]
    obtain ⟨rest, hr⟩ := strip_ret "r" _ (by decide) (by decide) (ret_ne_prb _)
    rw [hr]
    exact ⟨"c43-r1-r", rest, by decide, by decide, by rfl⟩
  | seedLink =>
    have he : SourceLabel.spell .seedLink = "c43-r1-RET:" ++ ("s" ++ "eed-link") := by decide
    rw [he]
    obtain ⟨rest, hr⟩ := strip_ret "s" _ (by decide) (by decide) (ret_ne_prb _)
    rw [hr]
    exact ⟨"c43-r1-s", rest, by decide, by decide, by rfl⟩
  | centre =>
    have he : SourceLabel.spell .centre = "c43-r1-RET:" ++ ("R" ++ "5-centre-port[]") := by
      decide
    rw [he]
    obtain ⟨rest, hr⟩ := strip_ret "R" _ (by decide) (by decide) (ret_ne_prb _)
    rw [hr]
    exact ⟨"c43-r1-R", rest, by decide, by decide, by rfl⟩

/-- Every raw RET source label is a stem (`c43-r1-PRB:`/`c43-r1-RET:`). -/
theorem spell_stem (a : SourceLabel) : Stem a.spell := by
  cases a with
  | prbClimb => exact Tile.Construction.Family.AlphabetPresenter.NP.Stem.lit (by decide)
  | retWire body => exact stem_lit (by decide) _
  | seedLink => exact Tile.Construction.Family.AlphabetPresenter.NP.Stem.lit (by decide)
  | centre => exact Tile.Construction.Family.AlphabetPresenter.NP.Stem.lit (by decide)

theorem sourceName_stem (k : Fin 290) :
    Stem (Tile.Construction.Return.SourceDecomposition.sourceName k) :=
  spell_stem (Tile.Construction.Return.RoleData.decode k)

theorem repairName_hstem (k : Fin 290) :
    HStem (Tile.Construction.Return.SourceDecomposition.repairName k) :=
  (strip_hstem (Tile.Construction.Return.RoleData.decode k)).append "#side0"

set_option backward.isDefEq.respectTransparency false in
theorem ret_owns (j k : Fin 4) : Owns j (r5Inventory.family (.ret k)) := by
  apply owns_of_free
  apply free_of_stem
  intro i l h
  change
      (Tile.Construction.Frames.Frozen.family k
      Tile.Construction.Return.SourceDecomposition.base).gen i zm = some l at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  rw [← hl, Tile.Construction.Frames.Frozen.label]
  apply Stem.append
  cases i with
  | inl i =>
    change Tile.Construction.Return.SourceDecomposition.native255.gen i _ = some x at hx
    simp only [Tile.Construction.Return.SourceDecomposition.native255,
        Tile.Construction.Family.Family.map, Function.comp_apply,
      GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
    obtain ⟨m, _, hm⟩ := hx
    rw [← hm]
    exact sourceName_stem m
  | inr i =>
    change Tile.Construction.Return.SourceDecomposition.repair194.gen i _ = some x at hx
    obtain ⟨m, hm⟩ := Tile.Construction.Seed.RootedNative.repair194_exists_k i _ x hx
    rw [hm]
    exact (repairName_hstem m).stem

theorem sideLabel_stem (s : Fin 4) (k : Fin 290) :
    Stem
        (Tile.Construction.Return.Side.sideLabel s
        (Tile.Construction.Return.SourceDecomposition.repairName k)) := by
  obtain ⟨p, rest, hp, hh, he⟩ := strip_hstem (Tile.Construction.Return.RoleData.decode k)
  have hsplit : Tile.Construction.Return.SourceDecomposition.repairName k = p ++
      (rest ++ "#side0") := by
    change Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.decode k).spell ++ "#side0" = _
    rw [he, String.append_assoc]
  obtain ⟨tail', ht⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte p
    (rest ++ "#side0") "#side0" ("#side" ++ toString s.val) (by decide) hh
  unfold Tile.Construction.Return.Side.sideLabel
  rw [hsplit, ht]
  exact stem_lit hp _

set_option backward.isDefEq.respectTransparency false in
theorem retSide_owns (j : Fin 4) (s : Fin 3) (k : Fin 4) :
    Owns j (r5Inventory.family (.retSide s k)) := by
  apply owns_of_free
  apply free_of_stem
  intro i l h
  change (Tile.Construction.Frames.Frozen.family k
      (Tile.Construction.Return.Side.sideBase (Tile.Construction.Return.Side.sideOfId s))).gen i
          zm = some l at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  rw [← hl, Tile.Construction.Frames.Frozen.label]
  apply Stem.append
  simp only [Tile.Construction.Return.Side.sideBase, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    Tile.Construction.Return.Side.sideTile, Option.map_eq_some_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨m, hm⟩ := Tile.Construction.Seed.RootedNative.repair194_exists_k i _ y hy
  rw [← hxy, hm]
  exact sideLabel_stem _ m

end Ret

theorem q6d_stock (k : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family (.q6d k)).stock) :
    ∃ u ∈ Tile.Construction.Family.FamiliesSmall.q6dFamily.stock, t =
        Tile.Construction.Frames.Frozen.tile k u := by
  change t ∈ (if k.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .q6d k).stock at ht
  by_cases hk : k.val = 0
  · rw [if_pos hk] at ht
    have hk0 : k = 0 := Fin.ext hk
    subst hk0
    exact ⟨t, ht, (Tile.Construction.Frames.Frozen.tile_zero t).symm⟩
  · rw [if_neg hk, Tile.Construction.Frames.FrozenFamilies.stock_frame] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u, hu, rfl⟩

theorem mk_zm (a b c d e f : Option String) : Tile.Construction.Family.FamiliesSmall.mk a b c d e f
    zm = e := by
  simp [Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm]

/-- **Q6D**: the even key's `−z` label is the even launch (not the target in any frame); the odd
key is the reader, and only its own frame carries the target. -/
theorem q6d_owns (j k : Fin 4) : Owns j (r5Inventory.family (.q6d k)) := by
  intro t ht he
  obtain ⟨u, hu, rfl⟩ := q6d_stock k t ht
  rw [Tile.Construction.Frames.Frozen.tile_apply, rot_zm] at he
  obtain ⟨a, ha, hla⟩ := Option.map_eq_some_iff.mp he
  simp only [Tile.Construction.Family.FamiliesSmall.q6dFamily,
      Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
    Tile.Construction.Family.FamiliesSmall.q6dKeys, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · rw [mk_zm] at ha
    cases ha
    obtain ⟨_, h2⟩ := cross (b := Tile.Construction.Labels.DRPString.portLabel) (by decide)
        portLabel_endsBr hla
    exact absurd h2 (by decide)
  · rw [mk_zm] at ha
    cases ha
    obtain ⟨rfl, -⟩ := cross (b := Tile.Construction.Labels.DRPString.portLabel) (by decide)
        portLabel_endsBr hla
    rfl

section Z10B

end Z10B

theorem family_owns (h : ReaderTables) (j : Fin 4) (f : Fam) : Owns j (r5Inventory.family f) := by
  cases f with
  | bgate k => exact bgate_owns j k
  | bgateSide s k => exact bgateSide_owns j s k
  | cbp side => exact cbp_owns h.cbp j side
  | cdprime k => exact cdprime_owns j k
  | drp k => exact drp_owns j k
  | f k => exact f_owns j k
  | fan side => exact fan_owns j side
  | fup side => exact fup_owns j side
  | leg k => exact leg_owns h.leg j k
  | originGate k => exact originGate_owns j k
  | originProbeRace k => exact originProbeRace_owns j k
  | originRetCd k => exact originRetCd_owns j k
  | originSeal k => exact originSeal_owns j k
  | q6d k => exact q6d_owns j k
  | q6eStitch k => exact q6eStitch_owns j k
  | q6e k => exact q6e_owns h.q6e j k
  | race55 k => exact race55_owns j k
  | ret k => exact ret_owns j k
  | retSide s k => exact retSide_owns j s k
  | seed => exact seed_owns j
  | z10b k => exact z10b_owns j k

/-- **The reader fibre census** (unfolded form): every installed tile with the frame-`j` odd
Q6SER HEAD launch on `−z` is the frame-`j` reader. -/
theorem census (h : ReaderTables) (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ r5Inventory.stock) (he : t zm = some (tgt j)) : t = readerT j := by
  obtain ⟨f, hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp ht
  exact family_owns h j f t hf he

/-- The frame-`j` launch spelled by `Tile.Construction.Family.F0TaggedCore.render` is the target. -/
theorem render_tgt (j : Fin 4) :
    Tile.Construction.Family.F0TaggedCore.render
        ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", j) = tgt j := by
  fin_cases j <;> decide

/-- **`Tile.Construction.Prefix.NativeSpell.ReaderFibreCensus`, unfolded** (its `loHead` literal,
its `readerTile j = Tile.Construction.Frames.Frozen.tile j
Tile.Construction.Seed.FirstAttach.firstReaderTile`), from the three table facts. -/
theorem readerFibreCensus_unfolded (h : ReaderTables) :
    ∀ (j : Fin 4) (t : PhysicalTile 3 String), t ∈
        Tile.Construction.Labels.Inventory.r5Inventory.stock →
      t Tile.Checker.TreeStock.zm = some (Tile.Construction.Family.F0TaggedCore.render
        ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", j)) →
      t = Tile.Construction.Frames.Frozen.tile j
          Tile.Construction.Seed.FirstAttach.firstReaderTile := by
  intro j t ht he
  rw [render_tgt] at he
  exact census h j t ht he

end Tile.Construction.Prefix.ReaderCensus



end

-- source: Tile.Construction.Prefix.NativeSpell
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NativeSpell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.PayloadScale (r5C r5M)

section Fibre

open Tile.Construction.Model.ServiceInstallLayout (incoming destination readerCell gateCell sideStep)

open Tile.Construction.Seed.StaticFacts (Y₀)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

end Fibre

/-- **The reader fibre census** from the three named generated-table facts
(`Tile.Construction.Prefix.ReaderCensus.ReaderTables`: the SELECT codebooks namespaced, the Q6E
codebook `ZLabel`-stemmed, the 74 literal LEG keys spelled `c43-word-`). -/
theorem readerFibreCensus_of_proof (h : Tile.Construction.Prefix.ReaderCensus.ReaderTables) :
    ReaderFibreCensus :=
  Tile.Construction.Prefix.ReaderCensus.readerFibreCensus_unfolded h

end Tile.Construction.Prefix.NativeSpell



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.NativeSpell in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3) in
open Tile.Construction.Model.PayloadScale (r5C r5M) in
open Tile.Construction.Model.ServiceInstallLayout (incoming destination readerCell gateCell sideStep) in
open Tile.Construction.Seed.StaticFacts (Y₀) in
theorem solution :
    ∀ (h : Tile.Construction.Prefix.ReaderCensus.ReaderTables),
    ReaderFibreCensus :=
  @Tile.Construction.Prefix.NativeSpell.readerFibreCensus_of_proof
end
