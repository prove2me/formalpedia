-- Prove2me | solution 1 for Tile.Construction.Family.OwnedFamRet.retSide_grammar
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:04:23.227093+00:00
-- url     : https://prove2.me/submissions/ec2dfbf0-b291-49a1-bacf-a33ac5fb938f

import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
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

-- source: Tile.Construction.Native.ProbeTailStringPrefix
section

set_option autoImplicit false

namespace Tile.Construction.Native.ProbeTailStringPrefix

theorem take_append_of_le (a x : String) (k : ℕ) (ha : k ≤ a.toList.length) :
    (a ++ x).toList.take k = a.toList.take k := by
  rw [String.toList_append, List.take_append_of_le_length ha]

/-- Two strings whose first `k` characters differ stay different after any suffixes. -/
theorem append_ne_of_take (a b x y : String) (k : ℕ)
    (ha : k ≤ a.toList.length) (hb : k ≤ b.toList.length)
    (hne : a.toList.take k ≠ b.toList.take k) : a ++ x ≠ b ++ y := by
  intro h
  have ht := congrArg (fun s : String => s.toList.take k) h
  rw [take_append_of_le a x k ha, take_append_of_le b y k hb] at ht
  exact hne ht

/-- Variant with a closed right-hand side. -/
theorem append_ne_of_take_closed (a b x : String) (k : ℕ)
    (ha : k ≤ a.toList.length) (hb : k ≤ b.toList.length)
    (hne : a.toList.take k ≠ b.toList.take k) : a ++ x ≠ b := by
  intro h
  have := append_ne_of_take a b x "" k ha hb hne
  rw [String.append_empty] at this
  exact this h

end Tile.Construction.Native.ProbeTailStringPrefix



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

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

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

end Replace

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

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

theorem stemGrammar_of_gen {P : List String} {F : Family String}
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    StemGrammar P F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A frozen frame only appends its suffix. -/
theorem stemIn_frame {P : List String} {ℓ : String} (h : StemIn P ℓ) (j : Fin 4) :
    StemIn P (Tile.Construction.Frames.Frozen.label j ℓ) :=
  h.append _

/-- A stem grammar of the generator survives a frozen frame. -/
theorem stemGrammar_frozen {P : List String} {F : Family String} (j : Fin 4)
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    ∀ (i : F.Index) (e : Direction 3) (l : String),
      Tile.Construction.Frames.Frozen.tile j (F.gen i) e = some l → StemIn P l := by
  intro i e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hl
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact stemIn_frame (h i _ x hx) j

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamRet
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamRet

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

/-- No stripped stem contains a start of the side tag `#side0`. -/
theorem stripped_noStart : ∀ p ∈ strippedStems, NoStartIn p "#side0" := by decide +kernel

/-- The side rename keeps a stripped stem. -/
theorem stemIn_side {l : String} (h : StemIn strippedStems l) (side : Fin 4) :
    StemIn strippedStems (Tile.Construction.Return.Side.sideLabel side l) := by
  obtain ⟨a, ha, b, rfl⟩ := h
  obtain ⟨tail, ht⟩ := replace_keep a b "#side0" ("#side" ++ toString side.val)
    (by decide) (stripped_noStart a ha)
  exact ⟨a, ha, tail, ht⟩

theorem ret_ne_prb (tail : String) :
    "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  exact Tile.Construction.Native.ProbeTailStringPrefix.append_ne_of_take_closed _ _ _ 9
    (by decide) (by decide) (by decide)

theorem strip_keep (head tail : String)
    (hn : Tile.Construction.Return.RetReplacePrefix.NoStartIn head "c43-r1-RET:") :
    ∃ rest, Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ (head ++ tail)) =
      ("c43-r1-" ++ head) ++ rest := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg (ret_ne_prb _)]
  obtain ⟨rest, hr⟩ := Tile.Construction.Return.RetReplacePrefix.replace_hit_keep
    "c43-r1-RET:" head tail "c43-r1-" (by decide) hn
  exact ⟨rest, by simpa only [String.append_assoc] using hr⟩

theorem noStart_ret : Tile.Construction.Return.RetReplacePrefix.NoStartIn "ret[" "c43-r1-RET:" := by
  intro q hq
  have hsize : "ret[".utf8ByteSize = 4 := by decide +kernel
  have hq' : q < 4 := by rw [← hsize]; exact hq
  interval_cases q <;> exact ⟨0, by decide, by decide, by decide⟩

theorem noStart_seed : Tile.Construction.Return.RetReplacePrefix.NoStartIn "seed-link"
    "c43-r1-RET:" := by
  intro q hq
  have hsize : "seed-link".utf8ByteSize = 9 := by decide +kernel
  have hq' : q < 9 := by rw [← hsize]; exact hq
  interval_cases q <;> exact ⟨0, by decide, by decide, by decide⟩

theorem noStart_centre :
    Tile.Construction.Return.RetReplacePrefix.NoStartIn "R5-centre-port[" "c43-r1-RET:" := by
  intro q hq
  have hsize : "R5-centre-port[".utf8ByteSize = 15 := by decide +kernel
  have hq' : q < 15 := by rw [← hsize]; exact hq
  interval_cases q <;>
    first | exact ⟨0, by decide, by decide, by decide⟩
          | exact ⟨1, by decide, by decide, by decide⟩

/-- **The RET source grammar**: the raw spelling and its stripped form, by semantic
constructor. -/
theorem source_stem (a : Tile.Construction.Return.Source.SourceLabel) :
    StemIn retStems a.spell ∧
        StemIn strippedStems (Tile.Construction.Return.SourceDecomposition.stripDriver
        a.spell) := by
  cases a with
  | prbClimb =>
    constructor
    · exact stemIn_head "" (String.append_empty).symm
    · change StemIn _ (Tile.Construction.Return.SourceDecomposition.stripDriver
        "c43-r1-PRB:win-climb[in]")
      simp only [Tile.Construction.Return.SourceDecomposition.stripDriver, if_true]
      exact stemIn_head "" (String.append_empty).symm
  | retWire body =>
    constructor
    · exact stemIn_tail (stemIn_head ("ret[" ++ (body ++ "]")) rfl)
    · obtain ⟨tail, ht⟩ := strip_keep "ret[" (body ++ "]") noStart_ret
      have e : ("c43-r1-" ++ "ret[" : String) = "c43-r1-ret[" := by decide +kernel
      rw [e] at ht
      exact stemIn_tail (stemIn_head tail ht)
  | seedLink =>
    have hlit : "c43-r1-RET:" ++ "seed-link" = "c43-r1-RET:seed-link" := by decide +kernel
    constructor
    · exact stemIn_tail (stemIn_head "seed-link" hlit.symm)
    · obtain ⟨tail, ht⟩ := strip_keep "seed-link" "" noStart_seed
      have e : ("c43-r1-" ++ "seed-link" : String) = "c43-r1-seed-link" := by decide +kernel
      rw [String.append_empty, hlit, e] at ht
      exact stemIn_tail (stemIn_tail (stemIn_head tail ht))
  | centre =>
    have hlit : "c43-r1-RET:" ++ "R5-centre-port[]" = "c43-r1-RET:R5-centre-port[]" := by
      decide +kernel
    have hlit2 : ("R5-centre-port[" ++ "]" : String) = "R5-centre-port[]" := by decide +kernel
    constructor
    · exact stemIn_tail (stemIn_head "R5-centre-port[]" hlit.symm)
    · obtain ⟨tail, ht⟩ := strip_keep "R5-centre-port[" "]" noStart_centre
      have e : ("c43-r1-" ++ "R5-centre-port[" : String) = "c43-r1-R5-centre-port[" := by
        decide +kernel
      rw [hlit2, hlit, e] at ht
      exact stemIn_tail (stemIn_tail (stemIn_tail (stemIn_head tail ht)))

theorem label_stem (k : Fin 290) :
    StemIn retStems (Tile.Construction.Return.RoleData.labelName k) ∧
    StemIn strippedStems (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)) :=
  source_stem (Tile.Construction.Return.RoleData.decode k)

theorem repair_stem (i : Tile.Construction.Return.SourceDecomposition.repair194.Index)
    (e : Direction 3)
    (l : String) (h : Tile.Construction.Return.SourceDecomposition.repair194.gen i e = some l) :
    StemIn strippedStems l := by
  obtain ⟨k, rfl⟩ := repair194_exists_k i e l h
  exact StemIn.append (label_stem k).2 "#side0"

theorem side_stem (side : Fin 4) (i : (Tile.Construction.Return.Side.sideBase side).Index)
    (e : Direction 3) (l : String)
    (h : (Tile.Construction.Return.Side.sideBase side).gen i e = some l) :
    StemIn strippedStems l := by
  change (Tile.Construction.Return.SourceDecomposition.repair194.gen i _).map
      (Tile.Construction.Return.Side.sideLabel side) =
    some l at h
  obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp h
  exact stemIn_side (repair_stem i _ raw hraw) side

/-- **RET_SIDE**: every face label has a stripped stem. -/
theorem retSide_grammar_proof (s : Fin 3) (j : Fin 4) :
    StemGrammar strippedStems (Inv.family (.retSide s j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j
    ((Tile.Construction.Return.Side.sideBase (Tile.Construction.Return.Side.sideOfId s)).gen i) e =
        some l at h
  exact stemGrammar_frozen (F := Tile.Construction.Return.Side.sideBase
      (Tile.Construction.Return.Side.sideOfId s))
    j (side_stem _) i e l h

end Tile.Construction.Family.OwnedFamRet



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OwnedFamRet in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Seed.RootedNative in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
theorem solution :
    ∀ (s : Fin 3) (j : Fin 4),
    StemGrammar strippedStems (Inv.family (.retSide s j)) :=
  @Tile.Construction.Family.OwnedFamRet.retSide_grammar_proof
end
