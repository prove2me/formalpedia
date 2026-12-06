-- Prove2me | solution 1 for Tile.Construction.Return.CdInstalledRepair.native_hit
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:09:32.920714+00:00
-- url     : https://prove2.me/submissions/41fb4da9-0b26-4b44-81ff-3ac294baa77f

import Definitions.hex_87.hex_08.Def_Tile_Construction_Return_CdInstalledRepair
import Definitions.hex_6e.hex_11.Def_Tile_Construction_Native_GateFibre4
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

open Tile.Construction.Return.CdNativeJ (RT tileOf konnTile gateTile refSys refStock)

open Tile.Construction.Return.CdCoherence (portName spellCD spellCD_face)

open Tile.Construction.Native.GateFibre4 (CdSpellRel)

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

theorem wireLabel_cd (s : Fin 4) (p : Port) :
    wireLabel s (.cd p) = cdLabel s p := by
  unfold wireLabel cdLabel
  rw [wireName_cd]

/-- Injectivity of the small, typed source-name grammar, not a generated dictionary. -/
theorem baseName_injective : Function.Injective baseName := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem wireLabel_injective (s : Fin 4) : Function.Injective (wireLabel s) := by
  intro a b h
  have ht := congrArg String.toList h
  simp only [wireLabel, Tile.Construction.Frames.Frozen.label, wireName, String.toList_append] at ht
  have hb := List.append_cancel_right
    (List.append_cancel_right (List.append_cancel_right ht))
  exact baseName_injective (String.toList_injective hb)

theorem cdLabel_injective (s : Fin 4) : Function.Injective (cdLabel s) := by
  intro p q h
  apply Wire.cd.inj
  apply wireLabel_injective s
  simpa only [wireLabel_cd] using h

theorem map_hit {A B : Type} (f : A → B) (hf : Function.Injective f)
    (o : Option A) (x : A) :
    o.map f = some (f x) ↔ o = some x := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
    have hx : a = x := hf he
    simpa only [hx] using ha
  · intro h
    rw [h]
    rfl

/-- The source-shaped gate has exactly its RET input and its BF output. -/
theorem gate_face (s : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.FrozenBgateSides.key s 2 (rotD 2 s e) =
      if e = yp then some (cdLabel s .dGate)
      else if e = zp then some (gateLaunch s) else none := by
  fin_cases s <;> rcases e with ⟨a, sign⟩ <;>
    fin_cases a <;> cases sign <;> rfl

/-- Only source-grammar short strings are compared here. -/
theorem gateLaunch_ne_cdLabel (s : Fin 4) (p : Port) :
    gateLaunch s ≠ cdLabel s p := by
  fin_cases s <;> fin_cases p <;> decide

/-- The extra KONN BSTOP face and gate BF face cannot match a CD port. -/
theorem native_hit_proof (hstart : StartShape) (s : Fin 4) (a : RT) (e : Direction 3) (p : Port) :
    fCS' s (spellCD 2 s) (tileOf a) (rotD 2 s e) = some (cdLabel s p) ↔
      tileOf a e = some p := by
  cases a with
  | role r =>
      change fCS' s (spellCD 2 s) (sourceFaces r) (rotD 2 s e) =
        some (cdLabel s p) ↔ sourceFaces r e = some p
      rw [fCS'_role hstart, spellCD_face]
      exact map_hit (cdLabel s) (cdLabel_injective s) (sourceFaces r e) p
  | konn =>
      change fCS' s (spellCD 2 s) konnTile (rotD 2 s e) =
        some (cdLabel s p) ↔ konnTile e = some p
      rw [fCS'_konn, konnCarrier,
        fN_eq_spellWire_of_source 2 s row_source_konn, spellWire_face]
      change (konnSource e).map (wireLabel s) = some (cdLabel s p) ↔
        konnTile e = some p
      rw [← wireLabel_cd s p,
        map_hit (wireLabel s) (wireLabel_injective s)]
      by_cases hx : e = xm
      · subst e
        simp [konnSource, konnTile]
      · by_cases hz : e = zm
        · subst e
          simp [konnSource, konnTile, hx]
        · simp [konnSource, konnTile, hx, hz]
  | gate =>
      change fCS' s (spellCD 2 s) gateTile (rotD 2 s e) =
        some (cdLabel s p) ↔ gateTile e = some p
      rw [fCS'_gate, gate_face]
      by_cases hy : e = yp
      · subst e
        simp only [if_true, gateTile, Option.some.injEq]
        exact ⟨fun h => cdLabel_injective s h, fun h => congrArg (cdLabel s) h⟩
      · by_cases hz : e = zp
        · subst e
          simp [hy, gateTile, gateLaunch_ne_cdLabel s p]
        · simp [hy, hz, gateTile]

end

end Tile.Construction.Return.CdInstalledRepair



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.CdInstalledRepair in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.CDprime (Port Role sourceFaces xp xm yp ym zp zm) in
open Tile.Construction.Labels.Inventory (r5Inventory) in
open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn startT) in
open Tile.Construction.Return.RetNativeJ (fN sideImg sideName rotD) in
open Tile.Construction.Return.RetResidue (fS) in
open Tile.Construction.Return.CdNativeJ (RT tileOf konnTile gateTile refSys refStock) in
open Tile.Construction.Return.CdCoherence (portName spellCD) in
open Tile.Construction.Native.GateFibre4 (CdSpellRel) in
open Tile.Construction.Family.AlphabetPresenter (ZStem) in
open String in
open String.Slice in
open String.Slice.Pattern in
open String.Slice.Pattern.Model in
open Tile.Construction.Labels.StringReplaceCertificate in
theorem solution :
    ∀ (hstart : StartShape) (s : Fin 4) (a : RT) (e : Direction 3) (p : Port),
    fCS' s (spellCD 2 s) (tileOf a) (rotD 2 s e) = some (cdLabel s p) ↔
      tileOf a e = some p :=
  @Tile.Construction.Return.CdInstalledRepair.native_hit_proof
end
