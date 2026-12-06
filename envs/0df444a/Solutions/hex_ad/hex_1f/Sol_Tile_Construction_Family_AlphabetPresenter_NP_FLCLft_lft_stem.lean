-- Prove2me | solution 1 for Tile.Construction.Family.AlphabetPresenter.NP.FLCLft.lft_stem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:52:26.866035+00:00
-- url     : https://prove2.me/submissions/e0f93d01-4556-4bbd-a9b2-5c7f57004ed0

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

-- source: Tile.Construction.Family.AlphabetPresenter
section

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel replace_keep replace_hit NoStartIn)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft)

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

section Lo

/-- Every TRAVEL source state name begins with `TRV`. -/
theorem trv_ssn (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV" ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  generalize Tile.Construction.Travel.TrvControl.stateName s = n
  cases n with
  | q c =>
    refine ⟨".q" ++ toString c, ?_⟩
    show "TRV.q" ++ toString c = _
    rw [← String.append_assoc, show ("TRV" ++ ".q" : String) = "TRV.q" by decide]
  | header m =>
    cases m
    all_goals first | exact ⟨".HD", by decide⟩ | exact ⟨".HT", by decide⟩
  | final k =>
    refine ⟨".END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, ?_⟩
    show "TRV.END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k = _
    rw [← String.append_assoc, show ("TRV" ++ ".END." : String) = "TRV.END." by decide]

theorem trv_lo_stem (p s) (n : Nat) :
    Stem (Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s n)) := by
  obtain ⟨r, hr⟩ := trv_ssn s
  cases p <;>
    (dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase,
        Tile.Construction.Travel.TrvSpelling.sourceStateName]; try
        simp only [hr, ← String.append_assoc]) <;> ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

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

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := Or.inl ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨rest, rfl⟩
  · exact Or.inl ⟨p, rest ++ x, hp, String.append_assoc ..⟩
  · exact Or.inr ⟨rest ++ x, by simp only [String.append_assoc]⟩

theorem LStem.stem {ℓ : String} (h : LStem ℓ) : Stem ℓ := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨rest, rfl⟩
  · exact ⟨p, rest, hp.1, rfl⟩
  · exact ⟨lftOddHead ++ "LFT1.END.", "LFT1D" ++ rest, by decide,
      by simp only [String.append_assoc]⟩

/-- **Copy spelling keeps the stem.** The two LFT1 renamings cannot touch a
good stem, and the mode suffix only appends. -/
theorem copySpell_stem (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {ℓ : String} (h : LStem ℓ) : Stem (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        ℓ) := by
  rcases h with h | ⟨rest, rfl⟩
  swap
  · have hk1 : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass,
        NoStartIn (lftOddHead ++ Tile.Construction.Passes.Lift.CopyFamily.passName j) "LFT1D" := by
            decide
    have hk2 : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass,
        Sep (lftOddHead ++ Tile.Construction.Passes.Lift.CopyFamily.passName j) := by decide
    unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
        Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
    have e : ("LFT1.END." ++ ("LFT1D" ++ rest) : String) = "LFT1.END.LFT1D" ++ rest := by
      rw [← String.append_assoc,
        show ("LFT1.END." ++ "LFT1D" : String) = "LFT1.END.LFT1D" by decide]
    rw [e]
    obtain ⟨t1, ht1⟩ := replace_hit lftOddHead rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) (by decide)
    rw [ht1, ← String.append_assoc]
    obtain ⟨t2, ht2⟩ :=
        replace_keep (lftOddHead ++ Tile.Construction.Passes.Lift.CopyFamily.passName j) t1 "LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) (hk1 j)
    rw [ht2]
    exact (((Stem.lit (hk2 j)).append _).append _).append _
  obtain ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ := h
  obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) h1
  obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j)
      (by decide) h2
  refine ⟨p, t2 ++ "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu, hs, ?_⟩
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell,
    Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell, ht1, ht2, String.append_assoc]

/-- A LIFT_1 `lo` port: separated at the parity (even), at the state name (odd), or the
odd `LFT1.END.LFT1D` port of the second `LStem` alternative. -/
theorem lft_lo_lstem (p : Parity) (s : State) (n : Nat) :
    LStem (northPortSpell (.lo p s n)) := by
  (dsimp only
      [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
      Tile.Construction.Passes.Lift.Lft1Control.sourceStateName]; try simp only [])
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = m
  cases p <;> rcases m with c | _ | (_ | _ | _) <;>
    (dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
        Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]; try
        simp only [← String.append_assoc]) <;>
    first
      | (((repeat (first | exact LStem.lit (by decide) | apply LStem.append))); done)
      | (refine Or.inr ⟨"," ++ toString n ++ "]" ++ "]]", ?_⟩
         simp only [← String.append_assoc]
         repeat (first | rfl | decide | congr 1))

theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g
  case lo p s n => exact lft_lo_lstem p s n
  all_goals
    (dsimp only [northPortSpell, northBase]; try simp only [← String.append_assoc])
    ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  (dsimp only [resetStartSpell]; try simp only []); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem resetStart_lstem (p : Parity) (k : RouteKey) : LStem (resetStart p k) := by
  (dsimp only [resetStart]; try simp only []); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (tailEdge p k i) := by
  simp only [tailEdge, routeLabel, keyed]; ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem tailFork_lstem (p : Parity) (k : RouteKey) : LStem (tailFork p k) := by
  simp only [tailFork, routeLabel, keyed]; ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    LStem (lowerStart p k first) := by
  simp only [lowerStart, routeLabel, keyed]; ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    LStem (lowerEdge p k first i) := by
  simp only [lowerEdge, routeLabel, keyed]; ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem westIn_lstem (p : Parity) (k : RouteKey) : LStem (westIn p k) := by
  simp only [westIn, routeLabel, keyed]; ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (westEdge p k i) := by
  simp only [westEdge, routeLabel, keyed]; ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem westArrive_lstem (p : Parity) (k : RouteKey) : LStem (westArrive p k) := by
  simp only [westArrive, routeLabel, keyed]; ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem upperStart_lstem (p : Parity) (k : RouteKey) : LStem (upperStart p k) := by
  simp only [upperStart, routeLabel, keyed]; ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (headEdge p k i) := by
  simp only [headEdge, routeLabel, keyed]; ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    LStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  cases p <;> (dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]; try
                  simp only []) <;> ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem shearLabel_lstem (g : String) (k : Nat) : LStem (shearLabel g k) := by
  (dsimp only [shearLabel]; try simp only []); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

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
    TileIn LStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _)))
      | (intro i _; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))))

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn LStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))),
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeReturnPiece p s b) := by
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
    TileIn LStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn LStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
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

theorem allIn_serialPiece {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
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
    AllIn LStem (routePieceN p k n) := by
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
      have hin : LStem (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_lstem p k
        · exact westEdge_lstem p k _
      have hout : LStem (if _h : w.val + 1 < 30 then westEdge p k w.val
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

theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact copySpell_stem j mu (ht e a ha)

theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) (hxs : AllIn LStem xs) :
    AllIn Stem (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu
                                        t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ hmem
  exact tileIn_copyTile j mu t (hxs _ hmem)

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

theorem copy_nextLaunch_stem (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        Stem (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · cases p <;> simp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell] <;> ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))
  · simp only [Tile.Construction.Travel.TrvRoute.trvLaunch]
    exact trv_lo_stem _ _ _

theorem allIn_copyOrderedPass (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu b) :=
      allIn_copyMap j mu _ (allIn_stationPiece p _ b)
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _ (allIn_routePieceN p .D _))
      (copy_nextLaunch_stem p j mu)

/-- **LFT stems.** Every present face of every generator tile of the R5 LFT
String family — the sheared LIFT_1 stations and keyed routes, and the
sheared LFT.2/3 copy passes — carries a label that begins with a separating
literal stem.  LIFT_1 labels have rename-stable literal heads
(`c43-r1-north[`, `c43-r1-guide…`, `c43-r1-edge[`, `c43-r1-reset-…`,
`c43-r1-shear[`); the copy renaming keeps those heads (`replace_keep`), the
mode suffix only appends, the receiver launch is a north17 port, and the
shear adds only `c43-r1-shear[` bridge labels. -/
theorem lft_stem_proof :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) | ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.union, Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).stem) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h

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

end Tile.Construction.Family.AlphabetPresenter



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.AlphabetPresenter in
open Tile.Construction.Family.AlphabetPresenter.NP in
open Tile.Construction.Family.AlphabetPresenter.NP.FLCLft in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Labels.Inventory (r5Inventory) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel NoStartIn) in
open Tile.Construction.Seed.ClosureZLabels (ZLabel) in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.Spelling in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvControl in
open Tile.Construction.Travel.TrvReader in
open Tile.Construction.Travel.TrvStore in
open Tile.Construction.Travel.TrvReturn in
open Tile.Construction.Travel.TrvGuide in
open Tile.Construction.Travel.TrvStation in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Passes.Delay.Core in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.Lft1Reader in
open Tile.Construction.Passes.Lift.Lft1Store in
open Tile.Construction.Passes.Lift.Lft1Return in
open Tile.Construction.Passes.Lift.Lft1Guide in
open Tile.Construction.Passes.Lift.Lft1Station in
open Tile.Construction.Passes.Lift.Lft1Route in
open Tile.Construction.Passes.Lift.Lft1Shear in
theorem solution :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) :=
  @Tile.Construction.Family.AlphabetPresenter.NP.FLCLft.lft_stem_proof
end
