-- Prove2me | solution 1 for Tile.Construction.Intake.DeliveryPrefixStock.lft_mem_star
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:38:55.802248+00:00
-- url     : https://prove2.me/submissions/d71042cf-f0eb-4c77-b884-77231bd920ec

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff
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

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.F0TaggedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Tile.Construction.Family.Family.stock_lift (FrameAction.tag0 String) F

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0TaggedCore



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

-- source: Tile.Construction.Family.F0Four
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Four

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem stock :
    family.stock =
      ((trvTagged.stock ∪ dlyTagged.stock) ∪ lftTagged.stock) ∪
        tdmTagged.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_stock_iff (t : PhysicalTile 3 FGlue) :
    t ∈ family.stock ↔
      t ∈ trvTagged.stock ∨ t ∈ dlyTagged.stock ∨
      t ∈ lftTagged.stock ∨ t ∈ tdmTagged.stock := by
  simp [stock]

end Tile.Construction.Family.F0Four



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Construction.Family.F0Four.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Tile.Construction.Family.Family.stock_union]

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- Every original generator is installed in its family. -/
theorem base_stock_subset (j : Fin 4) : (baseFamily j).stock ⊆ (family j).stock :=
  Finset.Subset.refl _

end Tile.Construction.Family.F0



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

/-- Both guide labels end in `]`. -/
theorem guideLabel_last : ∀ p : Bool, (guideLabel p).toList.getLast? = some ']' := by
  decide +kernel

theorem getLast?_append_ne (l y : String) (hy : y.toList ≠ []) :
    (l ++ y).toList.getLast? = y.toList.getLast? := by
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hy]

theorem getLast?_label (s : Fin 4) (l : String) :
    (Tile.Construction.Frames.Frozen.label s l).toList.getLast? =
      if s.val = 0 then l.toList.getLast? else (Tile.Construction.Frames.Frozen.suffix
                                                  s).toList.getLast? := by
  unfold Tile.Construction.Frames.Frozen.label
  split_ifs with h0
  · simp [Tile.Construction.Frames.Frozen.suffix, h0]
  · exact getLast?_append_ne _ _ (by simp [Tile.Construction.Frames.Frozen.suffix, h0])

/-- **Labels ending in the LFT copy mode suffix `~D`/`~T` are guide-free.** The last character
of a frame image is the mode letter (frame zero) or the frame digit; the guide image ends in `]`
or its own frame digit. Equal frames reduce to the source labels by injectivity. -/
theorem endsMode_guideFree (x : String) (mu : Bool) :
    GuideFree (x ++ "~" ++ (if mu then "T" else "D")) := by
  intro s j p heq
  have hm : (x ++ "~" ++ (if mu then "T" else "D")).toList.getLast? =
      some (if mu then 'T' else 'D') := by
    rw [getLast?_append_ne _ _ (by cases mu <;> decide)]
    cases mu <;> decide
  by_cases hsj : s = j
  · subst hsj
    have h := congrArg (fun z => z.toList.getLast?) (Tile.Construction.Frames.Frozen.label_injective
        s heq)
    rw [hm, guideLabel_last] at h
    cases mu <;> simp at h
  · have h := congrArg (fun z => z.toList.getLast?) heq
    rw [getLast?_label, getLast?_label, hm, guideLabel_last] at h
    fin_cases s <;> fin_cases j <;> cases mu
    all_goals first | exact absurd rfl hsj | (revert h; decide)

theorem frameTile_apply (s : Fin 4) (t : PhysicalTile 3 String) (d : Direction 3) :
    frameTile s t d =
      (t (((FrameAction.standard String).rotDir s).symm d)).map
          (Tile.Construction.Frames.Frozen.label s) := by
  simp only [frameTile, GlueLift.liftTile_apply, FrameAction.rotateTile_apply, Option.map_map]
  congr 1
  funext l
  simp only [Function.comp, FrameAction.tag0, FrameAction.standard_rotLabel, FrameAction.tagAdd,
    Equiv.coe_fn_mk, zero_add, Tile.Construction.Family.F0TaggedCore.render,
        Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix]
  split_ifs <;> simp [String.append_assoc]

/-- **No guide-free source tile is a deleted key in any frame.** -/
theorem frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : ∀ e l, t e = some l → GuideFree l) : ¬ Delete6 (frameTile s t) := by
  rintro ⟨side, p, _, he⟩
  have hf := congrFun he (Tile.Construction.Race.Race55Source.rot (side + 2)
      Tile.Checker.TreeStock.xm)
  rw [oldKey, oldFork_guide, frameTile_apply] at hf
  obtain ⟨l, hl, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact ht _ l hl s (side + 2) p hlab

/-- The guide-fork argument of a TRV guide port begins with `TRV.`. -/
theorem trv_stateName_head (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV." ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q c => exact ⟨"q" ++ toString c, by
      rw [← String.append_assoc]; exact congrArg (· ++ toString c) (by decide)⟩
  | header m => cases m
                · exact ⟨"HD", by decide⟩
                · exact ⟨"HT", by decide⟩
  | final k => exact ⟨"END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, by
      rw [← String.append_assoc]
      exact congrArg (· ++ Tile.Construction.Travel.TrvControl.renderFinalKey k) (by decide)⟩

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
theorem trv_northPort_stem (g : NorthPort) : GStem (northPortSpell g) := by
  cases g <;> unfold northPortSpell <;> dsimp only <;> ((try simp only [← String.append_assoc]) <;>
      ((repeat (first | unfold northBase | (fail "p5gf_unfold: nothing to unfold")))) <;> (try dsimp only) <;> (try simp only [← String.append_assoc])) <;>
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

/-- Every TRAVEL guide port begins with a literal guide/edge head. The guide-fork head runs
through the parity and the `TRV.` state-name head, so it differs from the RACE55 guide argument
`PROBE6…` at its first character. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : GStem (guidePortSpell p next g) := by
  cases g with
  | fork =>
    obtain ⟨r, hr⟩ := trv_stateName_head next
    unfold guidePortSpell
    dsimp only
    rw [hr]
    cases p <;> unfold paritySpell <;> (try dsimp only) <;>
      (try simp only [← String.append_assoc]) <;> ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))
  | _ =>
    unfold guidePortSpell
    (try dsimp only)
    (try simp only [← String.append_assoc])
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_resetStartSpell_stem (p : Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    GStem (resetStartSpell p s) := by
  ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold resetStartSpell | (fail "p5gf_unfold: nothing to unfold")))) <;>
      (try dsimp only) <;> (try simp only [← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold tailEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    GStem (lowerEdge p k b i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold lowerEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;>
      (try dsimp only) <;> (try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold westEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold headEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
theorem trv_nextLaunch_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (nextLaunch p k) := by
  cases k <;>
    ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold nextLaunch | (first | unfold trvLaunch | (first | unfold delayLaunch | (first | unfold tdmLaunch | (first | unfold tdnLaunch | (first | unfold northPortSpell | (first | unfold northBase | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.portSpell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase | (first | unfold Tile.Construction.Passes.Tdm.North.lo | (first | unfold Tile.Construction.Passes.Tdm.North.localLab | (first | unfold Tile.Construction.Passes.Tdm.North.baseLab | (first | unfold Tile.Construction.Passes.Tdm.North.rawLab | (first | unfold Tile.Construction.Passes.Tdm.Core.modeSpell | (fail "p5gf_unfold: nothing to unfold")))))))))))))))))) <;> (try dsimp only) <;>
        (try simp only [← String.append_assoc])) <;> ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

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

/-- The guide-fork argument of a LIFT_1 guide port begins with `LFT1.`. -/
theorem lft_stateName_head (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ∃ r, Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s = "LFT1." ++ r := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q c => exact ⟨"q" ++ toString c, by
      rw [← String.append_assoc]; exact congrArg (· ++ toString c) (by decide)⟩
  | header => exact ⟨"H", by decide⟩
  | final k => exact ⟨"END." ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k, by
      rw [← String.append_assoc]
      exact congrArg (· ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) (by decide)⟩

theorem northPort_lstem (g : NorthPort) : GStem (northPortSpell g) := by
  cases g <;>
    ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold northPortSpell | (first | unfold northBase | (fail "p5gf_unfold: nothing to unfold"))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;>
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    GStem (guidePortSpell p q g) := by
  cases g with
  | fork =>
    obtain ⟨r, hr⟩ := lft_stateName_head q
    unfold guidePortSpell
    (try dsimp only)
    rw [hr]
    cases p <;> unfold paritySpell <;> (try dsimp only) <;>
      (try simp only [← String.append_assoc]) <;> ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))
  | _ =>
    unfold guidePortSpell
    (try dsimp only)
    (try simp only [← String.append_assoc])
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem resetStartSpell_lstem (p : Parity) (q : State) :
    GStem (resetStartSpell p q) := by
  (((repeat (first | unfold resetStartSpell | (fail "p5gf_unfold: nothing to unfold")))) <;> (try dsimp only)); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem resetStart_lstem (p : Parity) (k : RouteKey) : GStem (resetStart p k) := by
  (((repeat (first | unfold resetStart | (fail "p5gf_unfold: nothing to unfold")))) <;> (try dsimp only)); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : GStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold tailEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem tailFork_lstem (p : Parity) (k : RouteKey) : GStem (tailFork p k) := by
  (((repeat (first | unfold tailFork | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    GStem (lowerStart p k first) := by
  (((repeat (first | unfold lowerStart | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    GStem (lowerEdge p k first i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold lowerEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;>
      (try dsimp only) <;> (try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem westIn_lstem (p : Parity) (k : RouteKey) : GStem (westIn p k) := by
  (((repeat (first | unfold westIn | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : GStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold westEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem westArrive_lstem (p : Parity) (k : RouteKey) : GStem (westArrive p k) := by
  (((repeat (first | unfold westArrive | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem upperStart_lstem (p : Parity) (k : RouteKey) : GStem (upperStart p k) := by
  (((repeat (first | unfold upperStart | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : GStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold headEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    GStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  (((repeat (first | unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch | (fail "p5gf_unfold: nothing to unfold")))) <;> (try dsimp only)); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem shearLabel_lstem (g : String) (k : Nat) : GStem (shearLabel g k) := by
  (((repeat (first | unfold shearLabel | (fail "p5gf_unfold: nothing to unfold")))) <;> (try dsimp only)); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

section Generic

variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3) (g : Option String)
    (ht : TileIn P t) (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool) (ha : TileIn P a.2) :
    TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool) (hb : TileIn P b.2) :
    TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
    rw [allIn_cons] at hxs
    have hnext : TileIn P (shifted cur).2 := hxs.1
    simp only [shearGo]
    split
    · rw [allIn_append, allIn_cons]
      exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
        ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
    · split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · rw [allIn_cons]
        exact ⟨hprev, ih _ _ hnext hxs.2⟩

/-- The source shear adds only its private bridge labels. -/
theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
    rw [allIn_cons] at hxs
    exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn GStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _)
      | (intro i _; exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn GStem t) :
    TileIn GStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn GStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))),
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn GStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn GStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn GStem t) :
    TileIn GStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))), allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))))

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn GStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn GStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn GStem (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_lstem p k
    · exact tailEdge_lstem p k
    · intro d g hdg; cases hdg; exact tailFork_lstem p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_lstem p k
    · exact lowerStart_lstem p k true
    · exact upperStart_lstem p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_lstem p k _
      · exact lowerEdge_lstem p k _
      · intro d g hdg; cases hdg; exact westIn_lstem p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : GStem (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_lstem p k
        · exact westEdge_lstem p k _
      have hout : GStem (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_lstem p k _
        · exact westArrive_lstem p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_lstem p k
      · exact lowerStart_lstem p k false
      · exact upperStart_lstem p k
  · apply allIn_serialPiece
    · exact upperStart_lstem p k
    · exact headEdge_lstem p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_lstem p k

theorem copySpell_guideFree (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (l : String) : GuideFree (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu l) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.modeName
  exact endsMode_guideFree _ mu

theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (t : PhysicalTile 3 String) :
        TileIn GuideFree (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  unfold Tile.Construction.Passes.Lift.CopyFamily.copyTile at h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact copySpell_guideFree j mu a

theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) :
    AllIn GuideFree (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu
                                            t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ _
  exact tileIn_copyTile j mu t

theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move) (launch : String)
    (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
    rw [allIn_cons] at hxs
    cases rest with
    | nil =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
    | cons b tail =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

theorem copy_nextLaunch_guideFree (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        GuideFree (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · unfold Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.modeName
    exact endsMode_guideFree _ mu
  · unfold Tile.Construction.Travel.TrvRoute.trvLaunch
    exact (FLCTrv.trv_northPort_stem _).guideFree

theorem allIn_copyOrderedPass (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn GuideFree (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn GuideFree (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu
        b) :=
      allIn_copyMap j mu _
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _) (copy_nextLaunch_guideFree p j mu)

/-- **LFT labels are guide-free.** Every present face of every generator tile of the R5 LFT
String family carries a label no frame turns into a RACE55 terminal-fork guide label: the
sheared LIFT_1 stations and keyed routes by their literal stems, the sheared LFT.2/3 copy
passes by their mode suffix. -/
theorem lft_guideFree :
    ∀ t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock, TileIn GuideFree t := by
  intro t ht
  have hu : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock =
      lift1Family.stock ∪ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock :=
    Tile.Construction.Family.Family.stock_union _ _
  have hu1 : lift1Family.stock = shearedStationFamily.stock ∪ shearedRouteFamily.stock :=
    Tile.Construction.Family.Family.stock_union _ _
  rw [hu, hu1, Finset.mem_union, Finset.mem_union] at ht
  rcases ht with (ht | ht) | ht
  · obtain ⟨⟨⟨p, s, b⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    intro e l h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).guideFree
  · obtain ⟨⟨⟨p, k, n0⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    intro e l h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).guideFree
  · obtain ⟨⟨⟨p, j, mu, n0, u, v⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    intro e l h
    have hmem : ∀ (xs : List Move) (n : Nat) (hn : n < xs.length) (d : Move),
        xs.getD n d ∈ xs := fun xs n hn d => by
      rw [List.getD_eq_getElem _ _ hn]; exact List.getElem_mem hn
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).guideFree) _
      (allIn_copyOrderedPass p j mu _) _ (hmem _ _ i.isLt _) e l h

end FLCLft

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

/-- **LIFT.** No catalog frame image of an LFT stock tile is a deleted terminal-fork key. -/
theorem lft_frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : ¬ Delete6
        (frameTile s t) :=
  frameTile_not_delete6 s t (FLCLft.lft_guideFree t ht)

end Tile.Construction.Family.ApexSeamF0GuideFree



end

-- source: Tile.Construction.Platform.TileNumbering
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.TileNumbering

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory

/-- Membership in the installed platform records the physical six-key replacement. -/
theorem mem_platform_iff (tile : R5Tile) :
    tile ∈ platform.tileSet ↔
      (tile ∈ r5Inventory.stock ∧ ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
          tile) ∨
        ∃ j p, j ≠ 2 ∧ tile = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p := by
  change tile ∈ installedInventory.stock ↔ _
  exact Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff tile

/-- An old installed tile survives when it is not one of the deleted keys. -/
theorem mem_platform_of_mem_old_stock (tile : R5Tile)
    (hstock : tile ∈ r5Inventory.stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 tile) :
    tile ∈ platform.tileSet :=
  (mem_platform_iff tile).2 (Or.inl ⟨hstock, hkeep⟩)

end Tile.Construction.Platform.TileNumbering



end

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

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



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

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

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

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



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

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem boundarySafe_separated (e : Direction 3) (s : String) (hs : Separated s) :
    BoundarySafe e s := ⟨hs.1,fun _ => hs.2⟩

theorem boundarySafe_head (e : Direction 3) (s : String)
    (hs : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head s) :
    BoundarySafe e s := boundarySafe_separated e s (head_separated s hs)

theorem movesIn_nil (P : Direction 3 → String → Prop) : MovesIn P [] := by
  intro m hm
  simp at hm

theorem movesIn_cons (P : Direction 3 → String → Prop)
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) : MovesIn P (a :: xs) ↔ FaceIn P a.2 ∧
        MovesIn P xs := by
  constructor
  · intro h
    exact ⟨h a (by simp),fun m hm => h m (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨ha,hxs⟩ m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ha
    · exact hxs m hm

theorem movesIn_append (P : Direction 3 → String → Prop)
    (xs ys : List Tile.Construction.Passes.Lift.Lft1Shear.Move) :
    MovesIn P (xs ++ ys) ↔ MovesIn P xs ∧ MovesIn P ys := by
  constructor
  · intro h
    exact ⟨fun m hm => h m (List.mem_append_left _ hm),
      fun m hm => h m (List.mem_append_right _ hm)⟩
  · rintro ⟨hx,hy⟩ m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hx m hm
    · exact hy m hm

theorem faceIn_setSome (P : Direction 3 → String → Prop) (t : PhysicalTile 3 String)
    (d : Direction 3) (s : String) (ht : FaceIn P t) (hs : P d s) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.setFace t d (some s)) := by
  intro e g h
  unfold Tile.Construction.Passes.Lift.Lft1Shear.setFace at h
  split_ifs at h with he
  · subst e
    cases h
    exact hs
  · exact ht e g h

theorem faceIn_setNone (P : Direction 3 → String → Prop) (t : PhysicalTile 3 String)
    (d : Direction 3) (ht : FaceIn P t) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.setFace t d none) := by
  intro e g h
  unfold Tile.Construction.Passes.Lift.Lft1Shear.setFace at h
  split at h
  · cases h
  · exact ht e g h

theorem faceIn_beforeBridge (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move) (g : String) (up : Bool)
        (ha : FaceIn P a.2) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a g up).2 :=
  faceIn_setSome P a.2 _ _ ha (hprivate _ _ _)

theorem faceIn_afterBridge (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move) (g : String) (up : Bool)
        (ha : FaceIn P a.2) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge a g up).2 :=
  faceIn_setSome P _ _ _ (faceIn_setNone P a.2 _ ha) (hprivate _ _ _)

theorem faceIn_bridgeTile (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (g : String) (up : Bool) (k : Fin 7) :
        FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile g up k) := by
  intro e s h
  unfold Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile at h
  split_ifs at h <;> cases h <;> exact hprivate _ _ _

theorem movesIn_bridgeMoves (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (a b : Tile.Construction.Passes.Lift.Lft1Shear.Move) (g : String) (up : Bool) :
    MovesIn P (Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves a b g up) := by
  intro m hm
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
  exact faceIn_bridgeTile P hprivate g up k

/-- The carried previous tile may already contain an incoming bridge edit.
The invariant therefore concerns that actual tile, not only oldPrev. -/
theorem shearGo_preserves (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (oldPrev shiftedPrev : Tile.Construction.Passes.Lift.Lft1Shear.Move)
        (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hprev : FaceIn P shiftedPrev.2) (hxs : MovesIn P xs) :
    MovesIn P (Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil =>
    exact (movesIn_cons P shiftedPrev []).mpr ⟨hprev,movesIn_nil P⟩
  | cons cur rest ih =>
    obtain ⟨hcur,hrest⟩ := (movesIn_cons P cur rest).mp hxs
    simp only [Tile.Construction.Passes.Lift.Lft1Shear.shearGo]
    split_ifs
    · apply (movesIn_cons P _ _).mpr
      refine ⟨faceIn_beforeBridge P hprivate _ _ _ hprev,?_⟩
      apply (movesIn_append P _ _).mpr
      exact ⟨movesIn_bridgeMoves P hprivate _ _ _ _,
        ih _ _ (faceIn_afterBridge P hprivate _ _ _ hcur) hrest⟩
    · apply (movesIn_cons P _ _).mpr
      refine ⟨faceIn_beforeBridge P hprivate _ _ _ hprev,?_⟩
      apply (movesIn_append P _ _).mpr
      exact ⟨movesIn_bridgeMoves P hprivate _ _ _ _,
        ih _ _ (faceIn_afterBridge P hprivate _ _ _ hcur) hrest⟩
    · exact (movesIn_cons P _ _).mpr ⟨hprev,ih _ _ hcur hrest⟩

theorem shearMoves_preserves (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) (hxs : MovesIn P xs) :
    MovesIn P (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs) := by
  cases xs with
  | nil => exact movesIn_nil P
  | cons a rest =>
    obtain ⟨ha,hr⟩ := (movesIn_cons P a rest).mp hxs
    exact shearGo_preserves P hprivate a (Tile.Construction.Passes.Lift.Lft1Shear.shifted a) rest ha
        hr

theorem setLastLaunch_preserves (P : Direction 3 → String → Prop)
    (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) (s : String) (hs : P zp s)
        (hxs : MovesIn P xs) :
    MovesIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs s) := by
  induction xs with
  | nil => exact movesIn_nil P
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := (movesIn_cons P a rest).mp hxs
    cases rest with
    | nil =>
      exact (movesIn_cons P _ []).mpr
        ⟨faceIn_setSome P a.2 zp s ha hs,movesIn_nil P⟩
    | cons b tail => exact (movesIn_cons P a _).mpr ⟨ha,ih hr⟩

theorem shear_private_safe (e : Direction 3) (g : String) (k : Nat) :
    BoundarySafe e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k) := by
  apply boundarySafe_head
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  ((
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem boundarySafe_shear (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hxs : MovesIn BoundarySafe xs) :
    MovesIn BoundarySafe (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs) :=
  shearMoves_preserves BoundarySafe shear_private_safe xs hxs

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositLiftBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositLiftBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

open Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Select.StoreSpelling

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.row Tile.Construction.Passes.Lift.Lft1Control.stateName
  Tile.Construction.Passes.Lift.Lft1Control.sourceStateName Tile.Construction.Passes.Lift.Lft1Control.written Tile.Construction.Passes.Lift.Lft1Control.step
  Tile.Construction.Passes.Lift.Lft1Control.finalKey

theorem Stable.literal (pre : String) (hp : PrefixHead pre)
    (hlong : NoStartIn pre "LFT1.END.LFT1D") (hshort : NoStartIn pre "LFT1D") :
    Stable pre := ⟨pre,"",by simp,hp,hlong,hshort⟩

theorem Stable.append {s : String} (h : Stable s) (x : String) : Stable (s ++ x) := by
  obtain ⟨pre,rest,rfl,hp,hlong,hshort⟩ := h
  exact ⟨pre,rest ++ x,String.append_assoc ..,hp,hlong,hshort⟩

theorem stable_spellSafe {s : String} (h : Stable s) : SpellSafe s := by
  obtain ⟨pre,rest,rfl,hp,hlong,hshort⟩ := h
  refine ⟨hp.append _,?_⟩
  intro j μ
  obtain ⟨t1,h1⟩ := replace_keep pre rest "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hlong
  obtain ⟨t2,h2⟩ := replace_keep pre t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j)
    (by decide) hshort
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  rw [h1,h2]
  exact ((hp.append t2).append "~").append _

/-- A short key is replaced after a fixed source prefix. The complete
known prefix guards against a partial longer match across its boundary. -/
theorem short_key_spellSafe (A Q tail : String)
    (hp : PrefixHead (A ++ "LFT"))
    (hlong : NoStartIn (A ++ "LFT1D" ++ Q) "LFT1.END.LFT1D")
    (hA : NoStartIn A "LFT1D") (hQ : NoStartIn Q "LFT1D") :
    SpellSafe (A ++ "LFT1D" ++ Q ++ tail) := by
  have hsplit : A ++ "LFT1D" = (A ++ "LFT") ++ "1D" := by
    rw [show "LFT1D" = "LFT" ++ "1D" by decide,String.append_assoc]
  refine ⟨by rw [hsplit]; exact ((hp.append _).append _).append _,?_⟩
  intro j μ
  obtain ⟨t1,h1⟩ := replace_keep (A ++ "LFT1D" ++ Q) tail "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hlong
  obtain ⟨t2,h2⟩ := replace_hit_keep A "LFT1D" Q t1
    (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) hA hQ
  have hout : (A ++ "LFT1D" ++ Q ++ t1).replace "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j) =
      A ++ (Tile.Construction.Passes.Lift.CopyFamily.passKey j ++ (Q ++ t2)) := by
    simpa only [String.append_assoc] using h2
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  rw [h1,hout]
  have hh := ((((hp.append (toString (j.val+2))).append Q).append t2).append "~").append
    (Tile.Construction.Passes.Lift.CopyFamily.modeName μ)
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.passKey,Tile.Construction.Passes.Lift.CopyFamily.passNumber,String.append_assoc] using hh

/-- A final-D state token is the longer first replacement. Its produced
dot immediately separates it from the second replacement pattern. -/
theorem finalD_spellSafe (A Q tail : String)
    (hp : PrefixHead (A ++ "LFT"))
    (hA : NoStartIn A "LFT1.END.LFT1D") (hQ : NoStartIn Q "LFT1.END.LFT1D")
    (hshort : NoStartIn (A ++ "LFT.") "LFT1D") :
    SpellSafe (A ++ "LFT1.END.LFT1D" ++ Q ++ tail) := by
  have hsplit : A ++ "LFT1.END.LFT1D" = (A ++ "LFT") ++ "1.END.LFT1D" := by
    rw [show "LFT1.END.LFT1D" = "LFT" ++ "1.END.LFT1D" by decide,String.append_assoc]
  refine ⟨by rw [hsplit]; exact ((hp.append _).append _).append _,?_⟩
  intro j μ
  obtain ⟨t1,h1⟩ := replace_hit_keep A "LFT1.END.LFT1D" Q tail
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hA hQ
  have hlong : (A ++ "LFT1.END.LFT1D" ++ Q ++ tail).replace "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) =
      (A ++ "LFT.") ++ (toString (j.val+2) ++ Q ++ t1) := by
    simpa only [Tile.Construction.Passes.Lift.CopyFamily.passName,Tile.Construction.Passes.Lift.CopyFamily.passNumber,String.append_assoc] using h1
  obtain ⟨t2,h2⟩ := replace_keep (A ++ "LFT.") (toString (j.val+2) ++ Q ++ t1)
    "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) hshort
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  rw [hlong,h2]
  simpa only [show "LFT." = "LFT" ++ "." by decide,String.append_assoc] using
    ((((hp.append ".").append t2).append "~").append (Tile.Construction.Passes.Lift.CopyFamily.modeName μ))

theorem lo_formula (p : Parity) (s : State) (n : Nat) :
    northPortSpell (.lo p s n) = loPrefix p ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s ++
      "," ++ toString n ++ "]]]" := by
  dsimp only [northPortSpell,northBase,Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,loPrefix]
  rw [show "]]]" = "]" ++ "]]" by decide]
  rw [show "c43-r1-north[north17[base,lo[" = "c43-r1-north[north17[base," ++ "lo[" by decide]
  simp only [String.append_assoc]

theorem lo_finalD_safe (p : Parity) (n : Nat) :
    SpellSafe (loPrefix p ++ "LFT1.END.LFT1D" ++ "," ++ toString n ++ "]]]") := by
  have h := finalD_spellSafe (loPrefix p) "," (toString n ++ "]]]")
    (by cases p <;> dsimp only [loPrefix,paritySpell] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
    (by cases p <;> decide) (by decide) (by cases p <;> decide)
  simpa only [String.append_assoc] using h

theorem northPort_safe (port : NorthPort) : SpellSafe (northPortSpell port) := by
  cases port with
  | lo p s n =>
    rw [lo_formula]
    unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
    cases hn : Tile.Construction.Passes.Lift.Lft1Control.stateName s with
    | q i =>
      cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,loPrefix,paritySpell] <;>
        ((
            (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
    | header =>
      cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,loPrefix,paritySpell] <;>
        ((
            (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
    | final key =>
      cases key with
      | D => exact lo_finalD_safe p n
      | T =>
        cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey,loPrefix,paritySpell] <;> ((
                                                                                                 (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                                                                    ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                                                          (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
      | dormantBad =>
        cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey,loPrefix,paritySpell] <;> ((
                                                                                                 (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                                                                    ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                                                          (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
  | _ =>
    dsimp only [northPortSpell,northBase]
    ((
        (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem guidePort_safe (p : Parity) (s : State) (port : GuidePort) :
    SpellSafe (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> ((
                                                     (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                              (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem resetD_safe (p : Parity) : SpellSafe (resetPrefix p ++ "LFT1D" ++ "]") := by
  simpa only [String.append_empty] using short_key_spellSafe (resetPrefix p) "]" ""
    (by cases p <;> dsimp only [resetPrefix,paritySpell] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                    ← String.append_assoc, String.reduceAppend]
                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                          (by decide +kernel))) | apply PrefixHead.append)))))
    (by cases p <;> decide) (by cases p <;> decide) (by decide)

theorem resetStartSpell_safe (p : Parity) (s : State) : SpellSafe (resetStartSpell p s) := by
  unfold resetStartSpell resetTokenSpell
  cases hf : finalKey s with
  | none => cases p <;> dsimp only [paritySpell] <;> ((
                                                         (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                            ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                  (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
  | some key =>
    cases key with
    | D =>
      have h := resetD_safe p
      dsimp only [resetPrefix] at h
      exact h
    | T => cases p <;> dsimp only [paritySpell] <;> ((
                                                        (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))
    | dormantBad => cases p <;> dsimp only [paritySpell] <;> ((
                                                                 (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                                    ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                          (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem resetStart_safe (p : Parity) (key : RouteKey) : SpellSafe (resetStart p key) := by
  cases key with
  | D =>
    dsimp only [resetStart,routeKeyName]
    have h := resetD_safe p
    dsimp only [resetPrefix] at h
    exact h
  | T => cases p <;> dsimp only [resetStart,routeKeyName,paritySpell] <;> ((
                                                                              (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                                                                                 ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                                                                                       (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem tailFork_safe (p : Parity) (key : RouteKey) : SpellSafe (tailFork p key) := by
  cases key with
  | D =>
    dsimp only [tailFork,routeLabel,keyed,routeKeyName]
    simp only [String.intercalate_singleton]
    have h := short_key_spellSafe (tailPrefix p) "" ""
      (by cases p <;> dsimp only [tailPrefix,paritySpell] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply PrefixHead.append)))))
      (by cases p <;> decide) (by cases p <;> decide) (by decide)
    dsimp only [tailPrefix] at h
    rw [show "]#" = "]" ++ "#" by decide] at h
    rw [show "c43-r1-reset-tail-fork[" = "c43-r1-" ++ "reset-tail-fork" ++ "[" by decide] at h
    simpa only [String.append_empty,String.append_assoc] using h
  | T =>
    cases p <;> dsimp only [tailFork,routeLabel,keyed,routeKeyName,paritySpell]
    all_goals simp only [String.intercalate_singleton]
    all_goals ((
                  (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                                     ← String.append_assoc, String.reduceAppend]
                                                                                                                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                           (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem tailEdge_safe (p : Parity) (key : RouteKey) (n : Nat) :
    SpellSafe (tailEdge p key n) := by
  dsimp only [tailEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem lowerStart_safe (p : Parity) (key : RouteKey) (first : Bool) :
    SpellSafe (lowerStart p key first) := by
  dsimp only [lowerStart,routeLabel,keyed]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem lowerEdge_safe (p : Parity) (key : RouteKey) (first : Bool) (n : Nat) :
    SpellSafe (lowerEdge p key first n) := by
  dsimp only [lowerEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem westIn_safe (p : Parity) (key : RouteKey) : SpellSafe (westIn p key) := by
  dsimp only [westIn,routeLabel,keyed]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem westEdge_safe (p : Parity) (key : RouteKey) (n : Nat) : SpellSafe (westEdge p key n) := by
  dsimp only [westEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem westArrive_safe (p : Parity) (key : RouteKey) : SpellSafe (westArrive p key) := by
  dsimp only [westArrive,routeLabel,keyed]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem upperStart_safe (p : Parity) (key : RouteKey) : SpellSafe (upperStart p key) := by
  dsimp only [upperStart,routeLabel,keyed]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem headEdge_safe (p : Parity) (key : RouteKey) (n : Nat) : SpellSafe (headEdge p key n) := by
  dsimp only [headEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ((
      (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                         ← String.append_assoc, String.reduceAppend]
                                                                                                                                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                               (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

theorem route_nextLaunch_safe (p : Parity) (key : RouteKey) :
    SpellSafe (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch,Tile.Construction.Passes.Delay.Control.Parity.flip,paritySpell] <;>
    ((
        (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append))))) (by decide) (by decide)))))

section Generic

variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

end Generic

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn SpellSafe (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_safe _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _)))
      | (intro i _; ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _))))

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn SpellSafe t) :
    TileIn SpellSafe (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_safe _
  · cases h; exact northPort_safe _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn SpellSafe t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _))),
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn SpellSafe (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_safe _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn SpellSafe (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_safe _
  · cases h; exact northPort_safe _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn SpellSafe t) :
    TileIn SpellSafe (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_safe _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _))), allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by ((exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _))))

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn SpellSafe (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_safe _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn SpellSafe (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_safe _ _ _
  · cases h; exact northPort_safe _
  · cases h; exact resetStartSpell_safe _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop} (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop} (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn SpellSafe (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_safe p k
    · exact tailEdge_safe p k
    · intro d g hdg; cases hdg; exact tailFork_safe p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_safe p k
    · exact lowerStart_safe p k true
    · exact upperStart_safe p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_safe p k _
      · exact lowerEdge_safe p k _
      · intro d g hdg; cases hdg; exact westIn_safe p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : SpellSafe (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_safe p k
        · exact westEdge_safe p k _
      have hout : SpellSafe (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_safe p k _
        · exact westArrive_safe p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_safe p k
      · exact lowerStart_safe p k false
      · exact upperStart_safe p k
  · apply allIn_serialPiece
    · exact upperStart_safe p k
    · exact headEdge_safe p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_safe p k

theorem allIn_boundarySafe (xs : List Move) (hxs : AllIn SpellSafe xs) :
    MovesIn BoundarySafe xs := by
  intro m hm e s h
  exact boundarySafe_head e s (Head.of_prefix (hxs m hm e s h).1)

theorem copyMap_boundarySafe (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) (hxs : AllIn SpellSafe xs) :
    MovesIn BoundarySafe (xs.map fun (q,t) => (q,Tile.Construction.Passes.Lift.CopyFamily.copyTile j μ t)) := by
  intro m hm e s h
  obtain ⟨⟨q,t⟩,ht,rfl⟩ := List.mem_map.mp hm
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile,GlueLift.liftTile_apply] at h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  exact boundarySafe_head e _ (Head.of_prefix ((hxs (q,t) ht e a ha).2 j μ))

theorem upward_north_safe (s : String) (hn : s.toList[7]? = some 'n') :
    BoundarySafe zp s := by
  constructor
  · intro q r j h
    rw [framedQuery,render_eq_frame] at h
    have hs := frame_char s j 7 'n' hn
    have hq := query_namespace q
    rcases hq with hq | hq
    all_goals
      have hquery := frame_char (querySpell q) r 7 _ hq
      rw [h,hs] at hquery
      contradiction
  · intro hz
    exact False.elim ((by decide : zp ≠ zm) hz)

theorem copy_nextLaunch_safe (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode) : BoundarySafe zp (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j μ) := by
  apply upward_north_safe
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
    repeat (apply char_append)
    decide
  · dsimp only [Tile.Construction.Travel.TrvRoute.trvLaunch,Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase]
    repeat (apply char_append)
    decide

theorem orderedPass_safe (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    MovesIn BoundarySafe (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j μ bits) := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass]
  apply (movesIn_append BoundarySafe _ _).mpr
  constructor
  · intro m hm
    obtain ⟨⟨b,i⟩,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨q,t⟩,ht,rfl⟩ := List.mem_map.mp hm
    exact copyMap_boundarySafe j μ _ (allIn_stationPiece p _ b) (q,t) ht
  · exact setLastLaunch_preserves BoundarySafe _ _ (copy_nextLaunch_safe p j μ)
      (copyMap_boundarySafe j μ _ (allIn_routePieceN p .D bits.length))

/-- Every actual generator of the installed LFT family satisfies the
all-query exclusion and the downward-only TRAVEL gate exclusion. -/
theorem lft_family_safe : ∀ i, FaceIn BoundarySafe (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i) := by
  rintro ((⟨⟨p,state,b⟩,i⟩ | ⟨⟨p,k,n0⟩,i⟩) | ⟨⟨p,j,μ,n0,u,v⟩,i⟩) e str h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,lift1Family,Tile.Construction.Family.Family.union,Sum.elim_inl,
      shearedStationFamily] at h
    exact boundarySafe_shear _ (allIn_boundarySafe _ (allIn_stationPiece p state b)) _
      (List.getElem_mem i.isLt) e _ h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,lift1Family,Tile.Construction.Family.Family.union,Sum.elim_inl,
      Sum.elim_inr,shearedRouteFamily] at h
    exact boundarySafe_shear _ (allIn_boundarySafe _ (allIn_routePieceN p k _)) _
      (List.getElem_mem i.isLt) e _ h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,Tile.Construction.Family.Family.union,Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact boundarySafe_shear _ (orderedPass_safe p j μ _) _
      (List.getElem_mem i.isLt) e _ h

theorem lft_query_empty (j r : Fin 4) (q : Query) (e : Direction 3) :
    (lftComponent j).fibre e (some (framedQuery q r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i))) e =
      some (framedQuery q r) at hf
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,Tile.Construction.Frames.Frozen.tile_apply] at hf
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hf
  exact (lft_family_safe i _ a ha).1 q r j (by simpa only [frozen_eq_frame] using he.symm)

end Tile.Construction.Passes.Delay.DepositLiftBoundary



end

-- source: Tile.Construction.Family.InstalledTdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.InstalledTdn

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

/-- A tagged frame-zero source tile installs in every frame once its frame image is not one of
the six deleted terminal-fork keys. The callers supply that exclusion per component
(`Tile.Construction.Family.ApexSeamF0GuideFree`). -/
theorem frame_of_plain_tagged_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : GlueLift.liftTile (FrameAction.tag0 String) t ∈
      Tile.Construction.Family.F0.taggedFamily.stock)
    (hnd : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Native.KeyParams.frameTile s t)) :
    Tile.Construction.Native.KeyParams.frameTile s t ∈ NativeStock := by
  have hb : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.baseFamily s).stock :=
    (Tile.Construction.Family.F0.mem_stock_baseFamily_iff s _).mpr ⟨_, ht, rfl⟩
  have hf : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.f s)).stock := by
    change Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.family s).stock
    exact Tile.Construction.Family.F0.base_stock_subset s hb
  have hm : Tile.Construction.Native.KeyParams.frameTile s t ∈
      Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f s,
        hf⟩
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _ hm hnd

theorem frame_lft_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) :
    Tile.Construction.Native.KeyParams.frameTile s t ∈ NativeStock := by
  refine frame_of_plain_tagged_mem s t ?_
      (Tile.Construction.Family.ApexSeamF0GuideFree.lft_frameTile_not_delete6 s t ht)
  rw [Tile.Construction.Family.F0.tagged_stock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
  exact Or.inr (Or.inr (Or.inl
    ((Tile.Construction.Family.F0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t, ht, rfl⟩)))

end

end Tile.Construction.Family.InstalledTdn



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

theorem native_mem_star_of_queryfree (F : Tile.Construction.Family.Family String)
    (t : PhysicalTile 3 String)
    (hnative : t ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet) (ht : t ∈ F.stock)
    (hq : ∀ (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (j : Fin 4)
        (e : Direction 3),
      F.fibre e (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
          j)) = ∅) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star t hnative
  intro he
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      he
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hq (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

theorem lft_mem_star_proof (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree
      (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent turn)
  · exact Tile.Construction.Family.InstalledTdn.frame_lft_mem turn t ht
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent turn) i
  · exact fun q j e => Tile.Construction.Passes.Delay.DepositLiftBoundary.lft_query_empty turn j q e

open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin)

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
theorem solution :
    ∀ (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock),
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  @Tile.Construction.Intake.DeliveryPrefixStock.lft_mem_star_proof
end
