-- Prove2me | solution 1 for Tile.Construction.Family.FChain.FLft.lft_stem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:44:18.417723+00:00
-- url     : https://prove2.me/submissions/820da0d9-7c9a-4ab4-b482-0564884edd7a

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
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

end Tile.Construction.Family.AlphabetPresenter



end

-- source: Tile.Construction.Family.FChainStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FChain

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads)

theorem sep_0 : Sep "c43-r1-north[" H := by decide

theorem sep_1 : Sep "c43-r1-guide-" H := by decide

theorem sep_2 : Sep "c43-r1-edge[" H := by decide

theorem sep_3 : Sep "c43-r1-reset-" H := by decide

theorem sep_4 : Sep "c43-r1-shear[" H := by decide

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.pre {ℓ : String} (h : Stem ℓ) : Pre ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- `String.intercalate` with a literal first field: the first field leads. -/
theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FChainTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.AlphabetPresenter

namespace FTrv

section Shared

end Shared

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL: parity, then the state-name root `TRV`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := NP.trv_ssn s
    cases p <;>
      (dsimp only [northPortSpell, northBase, Tile.Construction.Travel.TrvSpelling.sourceStateName,
          paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                               repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                           first
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                   (by decide)))) | apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := NP.trv_ssn c
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        Tile.Construction.Travel.TrvSpelling.sourceStateName, paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                               repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                           first
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                   (by decide)))) | apply Stem.append)))))))

theorem trv_lo_stem (p s) (n : Nat) :
    Stem (Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s n)) := trv_northPort_stem _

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

end FTrv

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FChainLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

theorem ba_left (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b)[i]? = a[i]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos a i h, ByteArray.getElem_append_left h]

theorem ba_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b)[i]? = b[i - a.size]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have h'' : i - a.size < b.size := by omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos b (i - a.size) h'',
    ByteArray.getElem_append_right h]

/-- A pattern that can start neither inside `h` nor inside `x` cannot start inside `h ++ x`
(each start position already disagrees inside its own piece). -/
theorem noStartIn_append {h x pat : String} (hh : NoStartIn h pat) (hx : NoStartIn x pat) :
    NoStartIn (h ++ x) pat := by
  intro q hq
  rw [String.toByteArray_append, ByteArray.size_append] at hq
  rw [String.toByteArray_append, ByteArray.size_append]
  by_cases hlt : q < h.toByteArray.size
  · obtain ⟨k, hk, hqk, hne⟩ := hh q hlt
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_left _ _ _ hqk]
    exact hne
  · obtain ⟨k, hk, hqk, hne⟩ := hx (q - h.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_right _ _ _ (by omega) (by omega)]
    have e : q + k - h.toByteArray.size = q - h.toByteArray.size + k := by omega
    rw [e]
    exact hne

theorem Pre.append {ℓ : String} (h : Pre ℓ) (x : String) : Pre (ℓ ++ x) :=
  ((Stem.lit h).append x).pre

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := Or.inl ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact Or.inl ⟨p, rest ++ x, hp, String.append_assoc ..⟩
  · exact Or.inr (Or.inl ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)
  · exact Or.inr (Or.inr ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)

/-- A head followed by a name that begins with `L` is stemmed. -/
theorem stem_L {h : String} (hp : Pre (h ++ "L")) (x rest : String) :
    Stem (h ++ ("L" ++ x ++ rest)) := by
  have := (Stem.lit hp).append (x ++ rest)
  simpa only [String.append_assoc] using this

theorem LStem.stem {ℓ : String} (h : LStem ℓ) : Stem ℓ := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact (Stem.lit hp.1).append rest
  · have e : ("LFT1.END.LFT1D" : String) = "L" ++ "FT1.END.LFT1D" := by decide
    rw [e]
    exact stem_L hh.1 _ _
  · have e : ("LFT1D" : String) = "L" ++ "FT1D" := by decide
    rw [e]
    exact stem_L hh.1 _ _

/-- The state name after an odd head: one of the three alternatives of `LStem`. -/
theorem lft_state_lstem (h : String) (hh : LHead h) (s : State) :
    LStem (h ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  obtain ⟨hp, h1, h2⟩ := hh
  have good : ∀ x y : String, NoStartIn ("L" ++ x) "LFT1.END.LFT1D" →
      NoStartIn ("L" ++ x) "LFT1D" → LStem (h ++ ("L" ++ x ++ y)) := by
    intro x y hx1 hx2
    refine Or.inl ⟨h ++ ("L" ++ x), y, ⟨?_, noStartIn_append h1 hx1, noStartIn_append h2 hx2⟩,
      by simp only [String.append_assoc]⟩
    rw [← String.append_assoc]
    exact Pre.append hp x
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = m
  cases m with
  | q c =>
    have e : ("LFT1.q" : String) = "L" ++ "FT1.q" := by decide
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by decide) (by decide)
  | header =>
    have e : ("LFT1.H" : String) = "L" ++ "FT1.H" ++ "" := by decide
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by decide) (by decide)
  | final key =>
    cases key with
    | D =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      exact Or.inr (Or.inl ⟨h, "", ⟨hp, h1, h2⟩, by
        rw [show ("LFT1.END." ++ "LFT1D" : String) = "LFT1.END.LFT1D" ++ "" by decide]⟩)
    | T =>
      have e : ("LFT1.END." ++ "LFT1T" : String) = "L" ++ "FT1.END.LFT1T" ++ "" := by decide
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by decide) (by decide)
    | dormantBad =>
      have e : ("LFT1.END." ++ "dormant-bad" : String) =
          "L" ++ "FT1.END.dormant-bad" ++ "" := by decide
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by decide) (by decide)

/-- An odd head followed by the key `LFT1D`. -/
theorem lft_keyD_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1D") :=
  Or.inr (Or.inr ⟨h, "", hh, by simp⟩)

/-- An odd head followed by the key `LFT1T`. -/
theorem lft_keyT_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1T") := by
  obtain ⟨hp, h1, h2⟩ := hh
  have e : ("LFT1T" : String) = "L" ++ "FT1T" := by decide
  refine Or.inl ⟨h ++ "LFT1T", "", ⟨?_, noStartIn_append h1 (by decide),
    noStartIn_append h2 (by decide)⟩, by simp⟩
  rw [e, ← String.append_assoc]
  exact Pre.append hp _

/-- **Copy spelling keeps the stem.**  The two LFT1 renamings cannot touch a good literal or
an odd head, they write `LFT.<n>` / `LFT<n>` after an odd head, and the mode suffix only
appends. -/
theorem copySpell_stem (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {ℓ : String} (h : LStem ℓ) : Stem (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        ℓ) := by
  have hname : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass,
      ∃ r, Tile.Construction.Passes.Lift.CopyFamily.passName j = "L" ++ r ∧
          NoStartIn ("L" ++ r) "LFT1D" := by
    intro j
    refine ⟨"FT." ++ toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j), ?_, ?_⟩
    · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
      rw [← String.append_assoc, show ("L" ++ "FT." : String) = "LFT." by decide]
    · revert j; decide
  have hkey : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass, ∃ r,
      Tile.Construction.Passes.Lift.CopyFamily.passKey j = "L" ++ r := by
    intro j
    refine ⟨"FT" ++ toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j), ?_⟩
    unfold Tile.Construction.Passes.Lift.CopyFamily.passKey
    rw [← String.append_assoc, show ("L" ++ "FT" : String) = "LFT" by decide]
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
  rcases h with ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ | ⟨h, rest, ⟨hp, h1, h2⟩, rfl⟩ |
    ⟨h, rest, ⟨hp, h1, h2⟩, rfl⟩
  · obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) h1
    obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey
        j) (by decide) h2
    rw [ht1, ht2]
    exact (((Stem.lit hs).append _).append _).append _
  · obtain ⟨r, hr, hn⟩ := hname j
    obtain ⟨t1, ht1⟩ := replace_hit h rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) h1
    rw [ht1, hr, ← @String.append_assoc h ("L" ++ r) t1]
    obtain ⟨t2, ht2⟩ := replace_keep (h ++ ("L" ++ r)) t1 "LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) (noStartIn_append h2 hn)
    rw [ht2]
    have hst : Stem (h ++ ("L" ++ r)) := by
      rw [← String.append_assoc]
      exact (Stem.lit hp).append r
    exact ((hst.append _).append _).append _
  · have hk : NoStartIn (h ++ "LFT1D") "LFT1.END.LFT1D" := noStartIn_append h1 (by decide)
    obtain ⟨t1, ht1⟩ := replace_keep (h ++ "LFT1D") rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hk
    rw [← String.append_assoc, ht1, @String.append_assoc h "LFT1D" t1]
    obtain ⟨t2, ht2⟩ := replace_hit h t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey
        j) (by decide) h2
    obtain ⟨r, hr⟩ := hkey j
    rw [ht2, hr]
    have hst : Stem (h ++ ("L" ++ r ++ t2)) := stem_L hp _ _
    exact (hst.append _).append _

/-- Every LIFT_1 north17 station port: parity, then (at parity `o`) the state name. -/
theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    cases p <;>
      (dsimp only
          [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
          paritySpell]
       ((
           ((try simp only [↓reduceIte, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                repeat (first
                                    | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                     first
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                             (by decide))), by decide, by decide⟩)
                                    | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                               (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                    first
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                            (by decide)))))), by decide, by decide⟩))))
                                    | apply LStem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
       ((
           ((try simp only [↓reduceIte, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                repeat (first
                                    | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                     first
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                             (by decide)
                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                             (by decide))), by decide, by decide⟩)
                                    | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                               (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                    first
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                            (by decide)))))), by decide, by decide⟩))))
                                    | apply LStem.append)))))))

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; ((
                                                                         ((try simp only [↓reduceIte, ← String.append_assoc,
                                                                             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                              repeat (first
                                                                                                  | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                   first
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                           (by decide))), by decide, by decide⟩)
                                                                                                  | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                                                             (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                                  first
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                          (by decide)))))), by decide, by decide⟩))))
                                                                                                  | apply LStem.append)))))))

/-- The station reset start: the token is `LFT1D`, `LFT1T`, `dormant-bad` or
`dormant-<state name>`. -/
theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  cases p
  · dsimp only [resetStartSpell, paritySpell]
    ((
        ((try simp only [↓reduceIte, ← String.append_assoc,
            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             repeat (first
                                 | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                  first
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                          (by decide))), by decide, by decide⟩)
                                 | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                            (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                 first
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                         (by decide)))))), by decide, by decide⟩))))
                                 | apply LStem.append))))))
  · dsimp only [resetStartSpell, paritySpell]
    simp only [← String.append_assoc, String.reduceAppend]
    apply LStem.append
    dsimp only [resetTokenSpell]
    split
    · exact lft_keyD_lstem _ (by ((
                                     (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                          first
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                  (by decide)))))), by decide, by decide⟩))))
    · exact lft_keyT_lstem _ (by ((
                                     (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                          first
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                  (by decide)))))), by decide, by decide⟩))))
    · ((
          ((try simp only [↓reduceIte, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               repeat (first
                                   | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                    first
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                            (by decide))), by decide, by decide⟩)
                                   | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                              (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                   first
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                           (by decide)))))), by decide, by decide⟩))))
                                   | apply LStem.append))))))
    · ((
          ((try simp only [↓reduceIte, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               repeat (first
                                   | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                    first
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                            (by decide)
                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                            (by decide))), by decide, by decide⟩)
                                   | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                              (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                   first
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                           (by decide)))))), by decide, by decide⟩))))
                                   | apply LStem.append))))))

theorem resetStart_lstem (p : Parity) (k : RouteKey) : LStem (resetStart p k) := by
  cases p
  · dsimp only [resetStart, paritySpell]
    ((
        ((try simp only [↓reduceIte, ← String.append_assoc,
            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             repeat (first
                                 | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                  first
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                          (by decide)
                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                          (by decide))), by decide, by decide⟩)
                                 | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                            (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                 first
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                         (by decide)))))), by decide, by decide⟩))))
                                 | apply LStem.append))))))
  · dsimp only [resetStart, paritySpell]
    simp only [← String.append_assoc, String.reduceAppend]
    apply LStem.append
    cases k
    · exact lft_keyD_lstem _ (by ((
                                     (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                          first
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                  (by decide)))))), by decide, by decide⟩))))
    · exact lft_keyT_lstem _ (by ((
                                     (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                          first
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                  (by decide)))))), by decide, by decide⟩))))

/-- A keyed route label is rename-stable as soon as its `c43-r1-<family>` head is. -/
theorem routeLabel_lstem (k : RouteKey) (family : String) (fields : List String)
    (h : LftGood ("c43-r1-" ++ family)) : LStem (routeLabel k family fields) := by
  simp only [routeLabel, keyed, ← String.append_assoc]
  repeat (first | exact LStem.lit h | apply LStem.append)

/-- A keyed route label of the family `edge`: rename-stable at its first field. -/
theorem routeLabel_lstem1 (k : RouteKey) (family f0 : String) (fields : List String)
    (h : LftGood ("c43-r1-" ++ family ++ "[" ++ f0)) :
    LStem (routeLabel k family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  simp only [routeLabel, keyed, hr, ← String.append_assoc]
  repeat (first | exact LStem.lit h | apply LStem.append)

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (tailEdge p k i) :=
  routeLabel_lstem1 _ _ _ _ (by ((
                                    ((try simp only [String.reduceAppend]); exact
                                        ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                      first
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                              (by decide))), by decide, by decide⟩))))

theorem tailFork_lstem (p : Parity) (k : RouteKey) : LStem (tailFork p k) :=
  routeLabel_lstem _ _ _ (by ((
                                 ((try simp only [String.reduceAppend]); exact
                                     ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   first
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                           (by decide))), by decide, by decide⟩))))

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    LStem (lowerStart p k first) :=
  routeLabel_lstem _ _ _ (by ((
                                 ((try simp only [String.reduceAppend]); exact
                                     ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   first
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                           (by decide))), by decide, by decide⟩))))

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    LStem (lowerEdge p k first i) :=
  routeLabel_lstem1 _ _ _ _ (by ((
                                    ((try simp only [String.reduceAppend]); exact
                                        ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                      first
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                              (by decide))), by decide, by decide⟩))))

theorem westIn_lstem (p : Parity) (k : RouteKey) : LStem (westIn p k) :=
  routeLabel_lstem _ _ _ (by ((
                                 ((try simp only [String.reduceAppend]); exact
                                     ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   first
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                           (by decide))), by decide, by decide⟩))))

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (westEdge p k i) :=
  routeLabel_lstem1 _ _ _ _ (by ((
                                    ((try simp only [String.reduceAppend]); exact
                                        ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                      first
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                              (by decide))), by decide, by decide⟩))))

theorem westArrive_lstem (p : Parity) (k : RouteKey) : LStem (westArrive p k) :=
  routeLabel_lstem _ _ _ (by ((
                                 ((try simp only [String.reduceAppend]); exact
                                     ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   first
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                           (by decide))), by decide, by decide⟩))))

theorem upperStart_lstem (p : Parity) (k : RouteKey) : LStem (upperStart p k) :=
  routeLabel_lstem _ _ _ (by ((
                                 ((try simp only [String.reduceAppend]); exact
                                     ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   first
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                           (by decide)
                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                           (by decide))), by decide, by decide⟩))))

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (headEdge p k i) :=
  routeLabel_lstem1 _ _ _ _ (by ((
                                    ((try simp only [String.reduceAppend]); exact
                                        ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                      first
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                              (by decide)
                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                              (by decide))), by decide, by decide⟩))))

/-- The LIFT_1 receiver launch `lo[<parity>,<parity>:kLFT.2,3]`. -/
theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    LStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
  generalize p.flip = q
  cases q <;> (dsimp only [paritySpell]; ((
                                             ((try simp only [↓reduceIte, ← String.append_assoc,
                                                 String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                  repeat (first
                                                                      | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                       first
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                               (by decide))), by decide, by decide⟩)
                                                                      | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                                 (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                     ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                      first
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                              (by decide)))))), by decide, by decide⟩))))
                                                                      | apply LStem.append)))))))

theorem shearLabel_lstem (g : String) (k : Nat) : LStem (shearLabel g k) := by
  dsimp only [shearLabel]
  ((
      ((try simp only [↓reduceIte, ← String.append_assoc,
          String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                           repeat (first
                               | (exact LStem.lit ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                first
                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                        (by decide)
                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                        (by decide)
                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                        (by decide)
                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                        (by decide)
                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                        (by decide)
                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                        (by decide))), by decide, by decide⟩)
                               | (with_reducible refine lft_state_lstem _ ?_ _; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                          (exact ⟨by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                              ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                               first
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                       (by decide)))))), by decide, by decide⟩))))
                               | apply LStem.append))))))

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
  · generalize p.flip = q
    cases q <;> (dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell,
                    paritySpell]; (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                      ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                                          String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                           repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                       first
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                               (by decide)))) | apply Stem.append)))))))
  · simp only [Tile.Construction.Travel.TrvRoute.trvLaunch]
    exact FTrv.trv_lo_stem _ _ _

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

end FLft

end Tile.Construction.Family.FChain



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FChain in
open Tile.Construction.Family.FChain.FLft in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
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
  @Tile.Construction.Family.FChain.FLft.lft_stem_proof
end
