-- Prove2me | solution 1 for Tile.Construction.Passes.Out.FanOutOwner.star_owning
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:29:30.728858+00:00
-- url     : https://prove2.me/submissions/242dc688-a913-4076-8d75-bfd621afe689

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_aa.hex_d1.Def_Tile_Construction_Passes_Fan_SpellInj
import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Definitions.hex_75.hex_7c.Def_Tile_Construction_Labels_LabelOwnershipR1PrefixEvenStitch
import Definitions.hex_49.hex_c6.Def_Tile_Construction_Orientation_Fan
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_6f.hex_6a.Thm_Tile_Construction_Labels_BFNamespaceCensus_f_faceB
import Theorems.hex_ee.hex_c2.Thm_Tile_Construction_Labels_BFNamespaceCensus_z10b_faceB
import Theorems.hex_16.hex_e6.Thm_Tile_Construction_Labels_BFNamespaceCensus_q6e_noBF
import Theorems.hex_13.hex_21.Thm_Tile_Construction_Passes_Fan_SpellInj_spell_injective
import Theorems.hex_ee.hex_90.Thm_Tile_Construction_Family_CodebookPremisesProved_q6eCodebookBF
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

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

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- One exact serializer boundary preserves the installed list, including its
order. Receiver reasoning below this boundary uses only typed constructors. -/
theorem keys_eq : keys = Tile.Construction.Family.FamiliesSmall.legKeys := by decide +kernel

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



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

theorem key_other (side outer : Fin 4) (d : Direction 3)
    (hd : d ≠ inputDir side outer) :
    key side outer d = Tile.Construction.Frames.FrozenBgate.frameKey (totalFrame side outer) d := by
  simp [key,hd]

theorem stock_family (side outer : Fin 4) :
    (family side outer).stock = {key side outer} := by
  simp [family,Tile.Construction.Family.Family.stock_ofList]

end Tile.Construction.Frames.FrozenBgateSides



end

-- source: Tile.Construction.Passes.Fan.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

end Tile.Construction.Passes.Fan.Route

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Route

theorem noLaunch_to_zm {t : PhysicalTile 3 Label}
    (h : NoLaunch t) : NoLaunchZm t := h zm

theorem noLaunch_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q, g₁ ≠ .bfLaunch q)
    (h₂ : ∀ q, g₂ ≠ .bfLaunch q) :
    NoLaunch (tile2 d₁ g₁ d₂ g₂) := by
  intro e q
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_gate_zm (p : Parity) (k : Bay) :
    NoLaunchZm (gateTile p k) := by
  intro q
  simp [gateTile, zm]

end Tile.Construction.Passes.Fan.StructuralLaunchFibre

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

theorem noLaunch_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoLaunch (readerTile p s b r) := by
  intro e q
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noLaunch_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoLaunch (guideTile p s i) := by
  intro e q
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noLaunch_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoLaunch (excursionTile p s b i) := by
  intro e q
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noLaunch_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoLaunch x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noLaunch_readerTile p s b r

theorem noLaunch_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoLaunch x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noLaunch_guideTile p s i

theorem noLaunch_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoLaunch x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noLaunch_excursionTile p s b i

end Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

theorem noLaunch_twoport (din : Direction 3) (gin : Label)
    (outPort : Option (Direction 3 × Label))
    (hin : ∀ q, gin ≠ .bfLaunch q)
    (hout : ∀ d g, outPort = some (d, g) → ∀ q, g ≠ .bfLaunch q) :
    NoLaunch (fun e => if e = din then some gin else selectedPort outPort e) := by
  intro e q h
  by_cases he : e = din
  · simp only [he, ↓reduceIte] at h
    exact hin q (Option.some.inj h)
  · simp only [he, ↓reduceIte] at h
    cases outPort with
    | none => simp [selectedPort] at h
    | some dg =>
      obtain ⟨d, g⟩ := dg
      simp only [selectedPort] at h
      by_cases hed : e = d
      · simp only [hed, ↓reduceIte] at h
        exact hout d g rfl q (Option.some.inj h)
      · simp [hed] at h

theorem noLaunch_serialTile (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hin : ∀ q, incoming ≠ .bfLaunch q)
    (hedge : ∀ k q, edge k ≠ .bfLaunch q)
    (hfinal : ∀ d g, finalPort = some (d, g) → ∀ q, g ≠ .bfLaunch q) :
    NoLaunch (serialTile xs producer incoming edge finalPort i) := by
  have hIn : ∀ q,
      (if i.val = 0 then incoming else edge (i.val - 1)) ≠ .bfLaunch q := by
    intro q
    split_ifs
    · exact hin q
    · exact hedge _ q
  have hOut : ∀ d g,
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) = some (d, g) →
      ∀ q, g ≠ .bfLaunch q := by
    intro d g h q
    split_ifs at h with hnext
    · cases h
      exact hedge _ q
    · exact hfinal d g h q
  exact
    (noLaunch_twoport
      (toward (point xs i) (prior xs producer i))
      (if i.val = 0 then incoming else edge (i.val - 1))
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) hIn hOut)

theorem noLaunch_westTile (p : Parity) (i : Fin 30) :
    NoLaunch (westTile p i) := by
  intro e q
  simp only [westTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_tailForkTile (p : Parity) :
    NoLaunch (tailForkTile p) := by
  intro e q
  simp only [tailForkTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_middleForkTile (p : Parity) :
    NoLaunch (middleForkTile p) := by
  intro e q
  simp only [middleForkTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_headTile (p : Parity) (x : Int)
    (i : Fin (headPoints x).length) : NoLaunch (headTile p x i) := by
  have hbase : NoLaunch (serialTile (headPoints x) (x, 8, 5)
      (.route p .upperStart) (fun k => .route p (.headEdge k)) none i) :=
    noLaunch_serialTile _ _ _ _ none i
      (by intro q; cases q <;> simp)
      (by intro k q; cases q <;> simp)
      (by intro d g h q; simp at h)
  intro e q h
  by_cases he : e = zp
  · cases hbay : forkBay x (point (headPoints x) i) with
    | none =>
      simp [headTile, he, hbay] at h
      exact hbase zp q h
    | some k => simp [headTile, he, hbay] at h
  · simp [headTile, he] at h
    exact hbase e q h

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Construction.Passes.Fan.StructuralLaunchRoute

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Construction.Passes.Fan.StructuralLaunchRoute

theorem roleTile_noLaunch_zm (p : Parity) (r : Role) :
    NoLaunchZm (roleTile p r) := by
  cases r with
  | tail i =>
      change NoLaunchZm (serialTile (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun k => .route p (.tailEdge k))
        (some (xm, .route p .tailFork)) i)
      apply noLaunch_to_zm
      apply noLaunch_serialTile
      · intro q; cases q <;> simp
      · intro k q; cases q <;> simp
      · intro d g h q; cases h; cases q <;> simp
  | tailFork => exact noLaunch_to_zm (noLaunch_tailForkTile p)
  | lowerFirst i =>
      change NoLaunchZm (serialTile (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun k => .route p (.lowerEdge true k))
        (some (xm, .west p .entrance)) i)
      apply noLaunch_to_zm
      apply noLaunch_serialTile
      · intro q; cases q <;> simp
      · intro k q; cases q <;> simp
      · intro d g h q; cases h; cases q <;> simp
  | lowerMiddle i =>
      change NoLaunchZm (serialTile (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun k => .route p (.lowerEdge false k))
        (some (xm, .west p .entrance)) i)
      apply noLaunch_to_zm
      apply noLaunch_serialTile
      · intro q; cases q <;> simp
      · intro k q; cases q <;> simp
      · intro d g h q; cases h; cases q <;> simp
  | west i => exact noLaunch_to_zm (noLaunch_westTile p i)
  | middleFork => exact noLaunch_to_zm (noLaunch_middleForkTile p)
  | head i => exact noLaunch_to_zm (noLaunch_headTile p (-1) i)
  | gate bay => exact noLaunch_gate_zm p bay

theorem routeRoleFamily_noLaunch_zm (q : Parity)
    (t : PhysicalTile 3 Label) (ht : t ∈ routeRoleFamily.stock) :
    t zm ≠ some (.bfLaunch q) := by
  obtain ⟨⟨p, r⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change roleTile p r = t at hi
  rw [← hi]
  exact roleTile_noLaunch_zm p r q

end Tile.Construction.Passes.Fan.StructuralRouteRoles

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralSerialReceivers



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

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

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

-- source: Tile.Construction.Passes.Fan.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchStoreReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

theorem noLaunch_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoLaunch (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noLaunch_tile2
  · intro q; simp
  · intro q; simp

theorem noLaunch_startTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (startTile p s b) := by
  cases p <;> exact noLaunch_north_tile2 _ _ _ _

theorem noLaunch_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (startSecondTile p s b) := by
  exact noLaunch_north_tile2 _ _ _ _

theorem noLaunch_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (bridgeStartTile p s b) := by
  exact noLaunch_north_tile2 _ _ _ _

theorem noLaunch_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (northCornerTile p s b) := by
  exact noLaunch_north_tile2 _ _ _ _

theorem noLaunch_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoLaunch (northRunTile p s b i) := by
  exact noLaunch_north_tile2 _ _ _ _

theorem noLaunch_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoLaunch x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noLaunch_north_tile2 _ _ _ _

theorem noLaunch_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoLaunch x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noLaunch_north_tile2 _ _ _ _

theorem noLaunch_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoLaunch x.2 := by
  cases p
  · simp [rawStorePiece, noLaunch_startTile, noLaunch_bridgeStartTile,
      noLaunch_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLaunch_northRunTile false s b i
    · exact noLaunch_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noLaunch_startTile, noLaunch_startSecondTile,
      noLaunch_bridgeStartTile, noLaunch_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLaunch_northRunTile true s b i
    · exact noLaunch_oddTerminal true s b (a, t) h

theorem noLaunch_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoLaunch (returnTile p s b i) := by
  intro e q
  simp only [returnTile]
  split_ifs <;> simp

theorem noLaunch_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoLaunch t) :
    NoLaunch (changedStoreTile p s b q t) := by
  intro e r
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the BF0 launch label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noLaunch_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoLaunch x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoLaunch t := noLaunch_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noLaunch_north_tile2 _ _ _ _
    · simpa only [hbridge] using noLaunch_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noLaunch_changedStoreTile p s b q t ht

theorem noLaunch_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoLaunch (changedReturnTile p s b i) := by
  intro e q
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noLaunch_returnTile p s b i e q

theorem noLaunch_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoLaunch t) :
    NoLaunch (changedLoTile p s b q t) := by
  intro e r
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r

theorem noLaunch_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoLaunch x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noLaunch_north_tile2 _ _ _ _

theorem noLaunch_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoLaunch x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noLaunch_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the BF0 launch label on every face. -/
theorem noLaunch_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoLaunch x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noLaunch_changedReturnTile p s b i
    · exact noLaunch_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noLaunch_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude BF0 launch on every face. -/
theorem noLaunch_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoLaunch x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noLaunch_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoLaunch t := by
      cases p
      · exact noLaunch_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noLaunch_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noLaunch_changedLoTile p s b q t ht

end Tile.Construction.Passes.Fan.StructuralLaunchStoreReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralWestReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

end Tile.Construction.Passes.Fan.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

end Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

set_option autoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralGuideReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Construction.Passes.Fan.StructuralLaunchStoreReturn

theorem noLaunch_forkTile (p : Parity) (s : State) (b : Bool) :
    NoLaunch (forkTile p s b) := by
  intro e q
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoLaunch x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noLaunch_readerPiece p s b x hreader
  · exact noLaunch_nativeStorePiece p s b x hstore
  · exact noLaunch_excursionPiece p s b x hexcursion
  · exact noLaunch_nativeReturnPiece p s b x hreturn

theorem noLaunch_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoLaunch x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noLaunch_nativeStationPiece p s b x hnative
  · exact noLaunch_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noLaunch_forkTile p s b

theorem stationFamily_noLaunch (q : Parity)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t zm ≠ some (.bfLaunch q) := by
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noLaunch_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno zm q

end Tile.Construction.Passes.Fan.StructuralLaunchStation

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteGuideExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

end Tile.Construction.Passes.Fan.StructuralRouteGuideExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralInventory

open Tile.Construction.Passes.Fan.StructuralLaunchStation

end Tile.Construction.Passes.Fan.StructuralCanonicalInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralWestReceivers

open Tile.Construction.Passes.Fan.StructuralWestExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

end Tile.Construction.Passes.Fan.StructuralWestJoint

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.ATAM

end Tile.Construction.Passes.Fan.StructuralGuideJoint



end

-- source: Tile.Construction.Labels.ReplaceChunks
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ReplaceChunks

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Select.StoreSpelling (NoStartIn)

theorem concat_cons (c : String) (cs : List String) : concat (c :: cs) = c ++ concat cs := rfl

theorem concat_nil : concat [] = "" := rfl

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

-- source: Tile.Construction.Passes.Fan.String
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.String

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem stock_sourceFamily (side : Fin 4) :
    (sourceFamily side).stock =
      ownFamily.stock.image (Tile.ATAM.GlueLift.liftTile (labelName side)) :=
  Tile.Construction.Family.Family.stock_lift _ _

theorem mem_sourceFamily_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (sourceFamily side).stock ↔
      ∃ s ∈ ownFamily.stock,
        Tile.ATAM.GlueLift.liftTile (labelName side) s = t := by
  rw [stock_sourceFamily]
  exact Finset.mem_image

theorem stock_family (side : Fin 4) :
    (family side).stock =
      (sourceFamily side).stock.image (Tile.Construction.Frames.Frozen.tile (outerFrame side)) :=
  Tile.Construction.Frames.Frozen.stock_family _ _

theorem mem_family_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family side).stock ↔
      ∃ s ∈ (sourceFamily side).stock,
        Tile.Construction.Frames.Frozen.tile (outerFrame side) s = t := by
  rw [stock_family]
  exact Finset.mem_image

end Tile.Construction.Passes.Fan.String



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

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Fan.SpellWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellWord

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte NoByte.append noStartIn_of_noByte noByte_toString)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk replace_chunks concat_cons concat_nil)

theorem ne_of_noStartIn {s pat : String} (hp : 0 < pat.toByteArray.size)
    (h : NoStartIn s pat) : s ≠ pat := by
  rintro rfl
  obtain ⟨k, hk, -, hne⟩ := h 0 hp
  exact hne (by simp)

/-- **Replacing the `FAN` token.** -/
theorem replace_fan (F B F' : String) (w : List Piece) (hw : GoodW w)
    (hF0 : 0 < F.toByteArray.size) (hFb : F.toByteArray[0]'hF0 = 70)
    (hB : 0 < B.utf8ByteSize ∧ NoStartIn B F) :
    (renderW F B w).replace F F' = renderW F' B w := by
  have hFne : F ≠ "" := by
    rintro rfl; simp at hF0
  have hlit : ∀ s, NoByte 70 s → NoStartIn s F := fun s hs =>
    noStartIn_of_noByte hF0 (hFb ▸ hs)
  rw [renderW, replace_chunks F F' hFne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr]
    | bf => simp [pieceStr, ne_of_noStartIn hF0 hB.2]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hF0 (hlit s this.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inl rfl
    | bf => exact Or.inr hB
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.1⟩

/-- **Replacing the `BF` token.** -/
theorem replace_bf (F B B' : String) (w : List Piece) (hw : GoodW w)
    (hB0 : 0 < B.toByteArray.size) (hBb : B.toByteArray[0]'hB0 = 66)
    (hF : 0 < F.utf8ByteSize ∧ NoStartIn F B) :
    (renderW F B w).replace B B' = renderW F B' w := by
  have hBne : B ≠ "" := by
    rintro rfl; simp at hB0
  have hlit : ∀ s, NoByte 66 s → NoStartIn s B := fun s hs =>
    noStartIn_of_noByte hB0 (hBb ▸ hs)
  rw [renderW, replace_chunks B B' hBne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr, ne_of_noStartIn hB0 hF.2]
    | bf => simp [pieceStr]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hB0 (hlit s this.2.2)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inr hF
    | bf => exact Or.inl rfl
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.2⟩

theorem fanTok_facts : ∀ side : Fin 4, ∃ h : 0 < (fanTok side).toByteArray.size,
    (fanTok side).toByteArray[0]'h = 70 := by decide

theorem bfTok_facts : ∀ side : Fin 4, ∃ h : 0 < (bfTok side).toByteArray.size,
    (bfTok side).toByteArray[0]'h = 66 := by decide

theorem fanTok_chunk : ∀ side : Fin 4, 0 < (fanTok side).utf8ByteSize ∧
    NoStartIn (fanTok side) "BF0" ∧ NoStartIn (fanTok side) (bfTok side) := by decide

theorem bfTok_chunk : ∀ side : Fin 4, 0 < (bfTok side).utf8ByteSize ∧
    NoStartIn (bfTok side) (fanTok side) ∧ NoStartIn "BF0" (fanTok side) := by decide

theorem fan0_chunk : 0 < "FAN0".utf8ByteSize ∧ ∀ side : Fin 4, NoStartIn "FAN0" (bfTok side) := by
  decide

theorem bf0_chunk : 0 < "BF0".utf8ByteSize ∧ NoStartIn "BF0" "FAN0" := by decide

/-- **The side spelling of a word replaces exactly its tokens.** -/
theorem sideSpell_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    Tile.Construction.Passes.Fan.String.sideSpell side (renderW "FAN0" "BF0" w) =
        renderW (fanTok side) (bfTok side) w := by
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  rw [replace_fan "FAN0" "BF0" ("FAN" ++ toString side.val) w hw (by decide) (by decide)
      bf0_chunk]
  exact replace_bf _ "BF0" ("BF" ++ toString side.val) w hw (by decide) (by decide)
    ⟨(fanTok_chunk side).1, (fanTok_chunk side).2.1⟩

/-- **The reverse replacement recovers the source rendering.** -/
theorem unSide_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    unSide side (renderW (fanTok side) (bfTok side) w) = renderW "FAN0" "BF0" w := by
  obtain ⟨hF0, hFb⟩ := fanTok_facts side
  obtain ⟨hB0, hBb⟩ := bfTok_facts side
  unfold unSide
  rw [replace_fan (fanTok side) (bfTok side) "FAN0" w hw hF0 hFb
      ⟨(bfTok_chunk side).1, (bfTok_chunk side).2.1⟩]
  exact replace_bf "FAN0" (bfTok side) "BF0" w hw hB0 hBb ⟨fan0_chunk.1, fan0_chunk.2 side⟩

theorem ssn (p : Parity) (s : State) :
    stateSourceName p s = paritySpell p ++ (":k" ++ stateName s) := by
  rw [stateSourceName, String.append_assoc]; rfl

/-- **Every FAN spelling is the rendering of its word.** -/
theorem spell_eq_word (g : Label) : spell g = renderW "FAN0" "BF0" (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  (dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
    excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell, word,
    northWord, baseW, tupW, oneW, routeW, renderW, pieceStr, List.map]) <;>
  apply String.toList_injective <;>
  simp only [ssn, stateName, SR, concat_cons, concat_nil, String.toList_append,
    String.reduceToList, List.cons_append, List.nil_append, List.append_assoc,
    List.append_nil]

theorem NB.app {a b : String} (ha : NB a) (hb : NB b) : NB (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoByte.append ha.2 hb.2⟩

theorem NB_par (p : Parity) : NB (paritySpell p) := by
  cases p <;> exact ⟨by decide, by decide⟩

theorem NB_bit (b : Bool) : NB (bitSpell b) := by
  cases b <;> exact ⟨by decide, by decide⟩

theorem NB_nat (n : Nat) : NB (toString n) :=
  ⟨noByte_toString 70 (by decide) n, noByte_toString 66 (by decide) n⟩

theorem NB_ite (c : Prop) [Decidable c] {a b : String} (ha : NB a) (hb : NB b) :
    NB (if c then a else b) := by
  split <;> assumption

theorem NB_SR (s : State) : NB (SR s) := NB_nat _

theorem NB_edge (e : StoreEdge) : NB (storeEdgeSpell e) := by
  cases e <;> exact ⟨by decide, by decide⟩

theorem pos_left {a b : String} (h : 0 < a.utf8ByteSize) : 0 < (a ++ b).utf8ByteSize := by
  simp only [String.utf8ByteSize_append]; omega

theorem good_lit {s : String} (h0 : 0 < s.utf8ByteSize) (h : NB s) : GoodP (.lit s) :=
  ⟨h0, h.1, h.2⟩

theorem good_cons_lit {s : String} {w : List Piece} (h0 : 0 < s.utf8ByteSize) (h : NB s)
    (hw : GoodW w) : GoodW (.lit s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact good_lit h0 h
  · exact hw x hx

theorem good_cons_fan {w : List Piece} (hw : GoodW w) : GoodW (.fan :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_cons_bf {w : List Piece} (hw : GoodW w) : GoodW (.bf :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_nil : GoodW [] := fun _ h => absurd h List.not_mem_nil

/-- **No literal piece of a FAN word has an `F` or a `B` byte.** -/
theorem word_good (g : Label) : GoodW (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  simp only [word, northWord, baseW, tupW, oneW, routeW] <;> ((
                                                                 repeat (first
                                                                     | exact good_nil
                                                                     | refine good_cons_fan ?_
                                                                     | refine good_cons_bf ?_
                                                                     | (refine good_cons_lit ?_ ?_ ?_ <;> [(open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (repeat (first | decide +kernel | apply pos_left))); (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                   first
                                                                                       | with_reducible apply Tile.Construction.Passes.Fan.SpellWord.NB.app
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_par _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_bit _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_nat _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_SR _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_edge _
                                                                                       | with_reducible apply @Tile.Construction.Passes.Fan.SpellWord.NB_ite
                                                                                       | decide +kernel)))); skip]))))

/-- **The side spelling of a FAN label is the side rendering of its word.** -/
theorem labelName_eq_word (side : Fin 4) (g : Label) :
    Tile.Construction.Passes.Fan.String.labelName side g =
        renderW (fanTok side) (bfTok side) (word g) := by
  unfold Tile.Construction.Passes.Fan.String.labelName
  rw [spell_eq_word]
  exact sideSpell_word side _ (word_good g)

/-- **The reverse replacement recovers the source spelling.** -/
theorem unSide_labelName (side : Fin 4) (g : Label) :
    unSide side (Tile.Construction.Passes.Fan.String.labelName side g) = spell g := by
  rw [labelName_eq_word, unSide_word side _ (word_good g), spell_eq_word]

/-- **Equal side spellings have equal source spellings.** -/
theorem labelName_eq_spell (side : Fin 4) {g g' : Label}
    (h : Tile.Construction.Passes.Fan.String.labelName side g =
        Tile.Construction.Passes.Fan.String.labelName side g') : spell g = spell g' := by
  rw [← unSide_labelName side g, ← unSide_labelName side g', h]

end Tile.Construction.Passes.Fan.SpellWord



end

-- source: Tile.Construction.Passes.Fan.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellInj

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

open Tile.Construction.Passes.Fan.SpellWord (ssn)

theorem apartL_ne {p q : List Char} (h : apartL p q = true) (a b : List Char) :
    p ++ a ≠ q ++ b := by
  induction p generalizing q with
  | nil => cases q <;> simp [apartL] at h
  | cons c cs ih =>
    cases q with
    | nil => simp [apartL] at h
    | cons d ds =>
      simp only [apartL, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      intro he
      simp only [List.cons_append, List.cons.injEq] at he
      rcases h with h | h
      · exact h he.1
      · exact ih h he.2

theorem apart_ne {P Q : String} (h : Apart P Q) (a b : String) (he : P ++ a = Q ++ b) : False := by
  have ht := congrArg String.toList he
  simp only [String.toList_append] at ht
  exact apartL_ne h _ _ ht

section Peel

end Peel

/-- **The FAN side spelling is injective.** -/
theorem labelName_injective (side : Fin 4) : Function.Injective
    (Tile.Construction.Passes.Fan.String.labelName side) :=
  fun _ _ h => spell_injective (Tile.Construction.Passes.Fan.SpellWord.labelName_eq_spell side h)

end Tile.Construction.Passes.Fan.SpellInj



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

-- source: Tile.Construction.Select.SkipRows
section

set_option autoImplicit false

namespace Tile.Construction.Select.SkipRows

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.SiteIndex

section Strings

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem getElem_of_eq {A B : ByteArray} (h : A = B) (i : ℕ) (hi : i < A.size) :
    A[i] = B[i]'(h ▸ hi) := by
  subst h
  rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Replacing a pattern one of whose bytes is absent from `x` leaves `x` unchanged. -/
theorem replace_of_noByte (x pat r : String) (hpat : pat ≠ "") (hx0 : 0 < x.utf8ByteSize)
    (k : ℕ) (hk : k < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[k] = b)
    (hx : NoByte b x) : x.replace pat r = x := by
  have hlt : x.toSlice.startPos < x.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx0
  have valid : IsValidSearchFrom pat x.toSlice.startPos
      [.rejected x.toSlice.startPos x.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ _ hmatch
      obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
      have hz := hbytes k hk
      have key : x.toSlice.copy.toByteArray = x.toByteArray := by rw [String.copy_toSlice]
      have hq : q.offset.byteIdx + k < x.toSlice.copy.toByteArray.size := by omega
      exact hx _ _ ((getElem_of_eq key _ hq).symm.trans (hz.symm.trans hb))
    · exact .endPos
  rw [replace_of_certificate x pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- One literal substitution between symbolic pieces: if the first pattern byte is
absent from the nonempty prefix `p` and the nonempty suffix `tail`, the only match is
the displayed one. -/
theorem replace_one_of_noByte (p pat tail r : String) (hpat : pat ≠ "")
    (hp0 : 0 < p.utf8ByteSize) (ht0 : 0 < tail.utf8ByteSize)
    (h0 : 0 < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[0] = b)
    (hp : NoByte b p) (ht : NoByte b tail) :
    (p ++ (pat ++ tail)).replace pat r = p ++ r ++ tail := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change p.utf8ByteSize ≤ (p ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < p.utf8ByteSize
    exact hp0
  have hpost : finish < s.endPos := by
    change (p ++ pat).utf8ByteSize < (p ++ (pat ++ tail)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (p ++ pat).toByteArray ++ tail.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmatch
    have hqi : q.offset.byteIdx < p.toByteArray.size := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key0 _ hq')
    rw [ByteArray.getElem_append_left (by simpa using hqi)] at hz'
    exact hp _ _ (hz'.symm.trans hb)
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq _ hmatch
    have hqi : (p ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key1 _ hq')
    rw [ByteArray.getElem_append_right (by simpa using hqi)] at hz'
    exact ht _ _ (hz'.symm.trans hb)
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (p ++ (pat ++ tail)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq, String.append_assoc]

end Strings

section Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Native.CommonSelectSourceDecoder

end Spelling

end Tile.Construction.Select.SkipRows



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamBFFree
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_faces_take9 : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    (seamFork j p d).all (fun l => l.toList.take 9 != bfChars) = true := by
  decide +kernel

/-- **No face of an inserted seam key is in the CBP namespace.** -/
theorem seamFork_face_not_BF (j : Fin 4) (p : Bool) (d : Direction 3) (l : String)
    (h : seamFork j p d = some l) : ¬ bfChars <+: l.toList := by
  have hall := seamFork_faces_take9 j p d
  rw [h] at hall
  exact not_prefix_of_take9 l hall

end Tile.Construction.FrameZero.ApexSeamRepair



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

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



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

/-- The source grammar remains sound after rotation and frame suffixing. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Labels.DRPString.frame j).FaceLabelsIn (allows j) := by
  intro i e l hl
  change (Tile.Construction.Labels.DRPString.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at hl
  cases he : Tile.Construction.Labels.DRPString.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [he] at hl
  | some s =>
    refine ⟨s, base_sound i _ s he, ?_⟩
    simpa [he] using hl

/-- The installed DRP entry is exactly the source-shaped D1 family in every
physical frame. This is the registry's DRP soundness component. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp j)).FaceLabelsIn (allows j) := by
  change (Tile.Construction.Labels.DRPString.frame j).FaceLabelsIn (allows j)
  exact sound j

end Tile.Construction.Labels.LabelOwnershipR1DRP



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

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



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

end NativePorts

section ItemTwo

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- Reading a generator tile: the face value is one of its six entries, the sixth only on
`+z`. -/
theorem tile_face (f : Fin 6 → GluePort String) (d : Direction 3) (a : String)
    (h : Tile.Construction.Family.Seed.tile f d = some a) :
    ∃ k : Fin 6, f k = some a ∧ (k.val = 5 → d = Tile.Construction.Seed.Closure.up) := by
  unfold Tile.Construction.Family.Seed.tile at h
  split_ifs at h with h0 h1 h2 h3 h4
  · exact ⟨0, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨1, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨2, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨3, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨4, h, fun h' => absurd h' (by decide)⟩
  · refine ⟨5, h, fun _ => ?_⟩
    rcases d with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, Tile.Construction.Seed.Closure.up]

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

theorem nativeLabel_drp (g : Tile.Construction.Prefix.ProbeReader.Label) :
    drpLabel (Tile.Construction.Labels.DRPSourceNative.nativeLabel g) := by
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
  exact ⟨out, rfl⟩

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

/-- Every `LEG` source label is spelled `"c43-word-"` followed by its name. -/
theorem leg_spell_prefix (l : Tile.Construction.Labels.LegSource.Label) :
    (Tile.Construction.Labels.LegSource.spell l).toList.take 9 = ("c43-word-" : String).toList := by
  cases l <;> (try (rename_i b; cases b)) <;> decide

theorem legKeys_prefix : ∀ t ∈ Tile.Construction.Family.FamiliesSmall.legKeys, ∀ (e : Direction 3)
    (l : String),
    t e = some l → l.toList.take 9 = ("c43-word-" : String).toList := by
  intro t ht e l hl
  rw [← Tile.Construction.Labels.LegSource.keys_eq] at ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp ht
  obtain ⟨lab, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e l hl
  exact leg_spell_prefix lab

/-- Every generator face of `Tile.Construction.Family.FamiliesSmall.legFamily` spells
`"c43-word-" ++ rest`. -/
theorem legFamily_prefix (i : Tile.Construction.Family.FamiliesSmall.legFamily.Index)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Family.FamiliesSmall.legFamily.gen i e = some l) : ∃ rest, l =
        "c43-word-" ++ rest := by
  have hmem : Tile.Construction.Family.FamiliesSmall.legFamily.gen i ∈
      Tile.Construction.Family.FamiliesSmall.legFamily.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have hmem2 : Tile.Construction.Family.FamiliesSmall.legFamily.gen i ∈
      Tile.Construction.Family.FamiliesSmall.legKeys := by
    unfold Tile.Construction.Family.FamiliesSmall.legFamily at hmem
    rwa [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset] at hmem
  have htake := legKeys_prefix _ hmem2 e l h
  refine ⟨String.ofList (l.toList.drop 9), ?_⟩
  calc l = String.ofList l.toList := (String.ofList_toList).symm
    _ = String.ofList (l.toList.take 9 ++ l.toList.drop 9) := by rw [List.take_append_drop]
    _ = String.ofList (l.toList.take 9) ++ String.ofList (l.toList.drop 9) := String.ofList_append
    _ = "c43-word-" ++ String.ofList (l.toList.drop 9) := by rw [htake, String.ofList_toList]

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

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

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

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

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

theorem FaceB.noBF {F : Tile.Construction.Family.Family String} (h : FaceB F) : NoBF F :=
  fun i e l hl => (h i e l hl).not_BFNs

/-- Appending a frame suffix keeps a stem. -/
theorem Stem.label {s : String} (h : Stem s) (j : Fin 4) :
    Stem (Tile.Construction.Frames.Frozen.label j s) :=
  h.append _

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

theorem seed_launch_stem : Stem Tile.Construction.Family.Seed.launch := by
  unfold Tile.Construction.Family.Seed.launch; exact Stem.lit (by decide)

theorem tdnLaunch_stem : Stem Tile.Construction.Family.SeedFrozenRoots.tdnLaunch := by
  unfold Tile.Construction.Family.SeedFrozenRoots.tdnLaunch; exact Stem.lit (by decide)

theorem normalize_stem {s : String} (h : Stem s) :
    Stem (Tile.Construction.Family.Seed.normalize s) := by
  unfold Tile.Construction.Family.Seed.normalize
  split_ifs
  · exact seed_launch_stem
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact h

theorem bond_stem (k : Nat) (a : String) (h : Tile.Construction.Family.Seed.bond k = some a) :
    Stem a := by
  simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at h
  subst h
  ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem rawLaunch_stem (t : Fin 5) : Stem (Tile.Construction.Family.Seed.rawLaunch t) := by
  unfold Tile.Construction.Family.Seed.rawLaunch
  exact seed_launch_stem.append _

theorem tile_stem (f : Fin 6 → GluePort String) (hf : ∀ k a, f k = some a → Stem a)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.Seed.tile f d = some a) :
        Stem a := by
  obtain ⟨k, hk, -⟩ := Tile.Construction.Seed.RootedNative.tile_face f d a h
  exact hf k a hk

theorem rootAtLaunch_stem (p : Fin 5) (m : Fin 16) (launch : String) (hl : Stem launch)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m
        launch d = some a) :
    Stem a := by
  unfold Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch at h
  refine tile_stem _ ?_ _ _ h
  intro k b hb
  try dsimp only at hb
  split_ifs at hb
  all_goals first | exact bond_stem _ _ hb | (cases hb; exact hl) | cases hb

/-- **SEED: no BF-namespace label on any face.** -/
theorem seed_faceB : FaceB (r5Inventory.family .seed) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e l h with
    ⟨p, m, h⟩ | ⟨p, m, t, h⟩ | ⟨m, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.node at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.root at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | (cases hb; exact rawLaunch_stem _) | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.centre at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ tdnLaunch_stem _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
  · unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

theorem drp_stem (a : String) : Stem (Tile.Construction.Labels.DRPString.drp a) :=
  ⟨"c43-r1-DRP:", a, by decide, rfl⟩

theorem drpLabel_stem {a : String} (h : Tile.Construction.Seed.RootedNative.drpLabel a) :
    Stem a := by
  obtain ⟨out, rfl⟩ := h
  exact ⟨"c43-r1-DRP:", out, by decide, rfl⟩

theorem oldLaunch_stem (p : Bool) : Stem (Tile.Construction.Labels.DRPString.oldLaunch p) := by
  cases p <;> simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true,
                  ↓reduceIte] <;>
    exact Stem.lit (by decide)

theorem portLabel_stem : Stem Tile.Construction.Labels.DRPString.portLabel := by
  unfold Tile.Construction.Labels.DRPString.portLabel; exact Stem.lit (by decide)

theorem launch_stem (p cont : Bool) :
    Stem (if cont then Tile.Construction.Labels.DRPString.contLaunch p else
                        Tile.Construction.Labels.DRPString.oldLaunch p) := by
  cases cont
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact oldLaunch_stem p
  · simp only [↓reduceIte]; exact drp_stem _

theorem native_TS (t : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) :
    TS (GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel t) := by
  intro d a ha
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact drpLabel_stem (Tile.Construction.Seed.RootedNative.nativeLabel_drp g)

theorem station_TS (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.stationTiles p b) : TS t := by
  simp only [Tile.Construction.Labels.DRPString.stationTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with (ht | ht) | rfl
  · simp only [Tile.Construction.Labels.DRPSourceNative.nativeTiles,
      Tile.Construction.Labels.DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_TS u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_TS u
  · intro d a ha
    unfold Tile.Construction.Labels.DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> exact drp_stem _

theorem serial_TS (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfinal : Stem finalFace.2) (i : Fin points.length) :
    TS (Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace
        i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [Tile.Construction.Labels.DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact hin
    | exact hedge _
    | exact hfinal

theorem serial_list_TS (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfinal : Stem finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.serialTiles points producer incoming edge
        finalFace) : TS t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_TS points producer incoming edge finalFace hin hedge hfinal i

theorem fork_TS (t : PhysicalTile 3 String)
    (ht : ∀ d a, t d = some a → ∃ s, a = Tile.Construction.Labels.DRPString.drp s) : TS t := by
  intro d a ha
  obtain ⟨s, rfl⟩ := ht d a ha
  exact drp_stem s

theorem route_TS (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.routeTiles p cont n) : TS t := by
  simp only [Tile.Construction.Labels.DRPString.routeTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with ((ht | rfl) | ht) | ht
  · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (drp_stem _) t ht
  · apply fork_TS
    intro d a ha
    unfold Tile.Construction.Labels.DRPString.tailFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (drp_stem _) t ht
    · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (drp_stem _) t ht
    · apply fork_TS
      intro d a ha
      unfold Tile.Construction.Labels.DRPString.middleFork at ha
      split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (launch_stem p cont) t ht

theorem raw_TS (i : Tile.Construction.Labels.DRPString.SourceRole) :
    TS (Tile.Construction.Labels.DRPString.rawGen i) := by
  rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
  · exact station_TS _ _ _ (List.getElem_mem k.isLt)
  · exact route_TS _ _ _ _ (List.mem_of_mem_dropLast (List.getElem_mem k.isLt))
  · intro d a ha
    simp only [Tile.Construction.Labels.DRPString.rawGen,
        Tile.Construction.Labels.DRPString.routeHead, Tile.Construction.Labels.DRPString.headTile]
        at ha
    split_ifs at ha <;> cases ha
    all_goals first
      | exact drp_stem _
      | exact launch_stem p cont
      | exact oldLaunch_stem _

theorem repaired_TS : TS Tile.Construction.Labels.DRPString.repairedHead := by
  intro d a ha
  simp only [Tile.Construction.Labels.DRPString.repairedHead,
      Tile.Construction.Labels.DRPString.headTile] at ha
  split_ifs at ha <;> cases ha
  all_goals first
    | exact drp_stem _
    | exact portLabel_stem

/-- **DRP: every face of every installed DRP frame family is stemmed.** -/
theorem drp_faceB (j : Fin 4) : FaceB (r5Inventory.family (.drp j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1DRP.installed_sound j i e l h
  subst hl
  apply Stem.label
  rcases hs with ⟨r, _, hr⟩ | hr
  · exact raw_TS r _ s hr
  · exact repaired_TS _ s hr

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

theorem mk_cases (a b c d e f : GluePort String) (q : Direction 3) (x : String)
    (h : Tile.Construction.Family.FamiliesSmall.mk a b c d e f q = some x) :
    (f = some x ∧ q = zp) ∨ a = some x ∨ b = some x ∨ c = some x ∨ d = some x ∨
      e = some x := by
  unfold Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · refine Or.inl ⟨h, ?_⟩
    rcases q with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem omk_cases (a b c d e f : GluePort String) (q : Direction 3) (x : String)
    (h : Tile.Construction.Family.OriginE.mk a b c d e f q = some x) :
    (f = some x ∧ q = zp) ∨ a = some x ∨ b = some x ∨ c = some x ∨ d = some x ∨
      e = some x := by
  unfold Tile.Construction.Family.OriginE.mk at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · refine Or.inl ⟨h, ?_⟩
    rcases q with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, zp]

/-- The frame rotations fix `+z`. -/
theorem perm_zp (j : Fin 4) {e : Direction 3}
    (hz : (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow j.val)).symm e = zp) : e = zp := by
  have h0 : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm zp = zp := by
    fin_cases j <;> rfl
  exact (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm.injective (hz.trans h0.symm)

/-- On the RET literal slot no BF label sits. -/
theorem ret_not_BFNs (j : Fin 4) : ¬ BFNs (Tile.Construction.Frames.Frozen.label j
    "c43-r1-RET:ret[D,gate]") :=
  ((Stem.lit (by decide)).label j).not_BFNs

/-- A BF-namespace face of a framed BGATE key is its `+z` face. -/
theorem frameKey_dir (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) (hb : BFNs l) : e = zp := by
  unfold Tile.Construction.Frames.FrozenBgate.frameKey at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey at ha
  rcases mk_cases _ _ _ _ _ _ _ _ ha with ⟨_, hz⟩ | h1 | h1 | h1 | h1 | h1
  · exact perm_zp j hz
  all_goals first | (cases h1; exact absurd hb (ret_not_BFNs j)) | cases h1

/-- A BF-namespace face of an installed BGATE tile is its `+z` face. -/
theorem bgate_dir (j : Fin 4) (i : (r5Inventory.family (.bgate j)).Index) (e : Direction 3)
    (l : String) (h : (r5Inventory.family (.bgate j)).gen i e = some l) (hb : BFNs l) :
    e = zp := by
  have hmem := Tile.Construction.Family.Family.gen_mem_stock (r5Inventory.family (.bgate j)) i
  generalize (r5Inventory.family (.bgate j)).gen i = t at hmem h
  change t ∈ (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).stock at hmem
  by_cases hj : j.val = 0
  · rw [if_pos hj] at hmem
    simp only [Tile.Construction.Family.FamiliesSmall.bgateFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    subst hmem
    unfold Tile.Construction.Family.FamiliesSmall.bgateKey at h
    rcases mk_cases _ _ _ _ _ _ _ _ h with ⟨_, hz⟩ | h1 | h1 | h1 | h1 | h1
    · exact hz
    all_goals first | (cases h1; exact absurd hb ((Stem.lit (by decide)).not_BFNs)) | cases h1
  · rw [if_neg hj, Tile.Construction.Frames.FrozenBgate.stock_family] at hmem
    rw [Finset.mem_singleton] at hmem
    subst hmem
    exact frameKey_dir j e l h hb

/-- A BF-namespace face of an installed BGATE_SIDE tile is its `+z` face. -/
theorem bgateSide_dir (side outer : Fin 4)
    (i : (r5Inventory.family (.bgateSide side outer)).Index) (e : Direction 3) (l : String)
    (h : (r5Inventory.family (.bgateSide side outer)).gen i e = some l)
    (he : e ≠ Tile.Construction.Frames.FrozenBgateSides.inputDir side outer) (hb : BFNs l) : e =
        zp := by
  have hmem := Tile.Construction.Family.Family.gen_mem_stock
      (r5Inventory.family (.bgateSide side outer)) i
  generalize (r5Inventory.family (.bgateSide side outer)).gen i = t at hmem h
  change t ∈ (Tile.Construction.Frames.FrozenBgateSides.family side outer).stock at hmem
  rw [Tile.Construction.Frames.FrozenBgateSides.stock_family, Finset.mem_singleton] at hmem
  subst hmem
  rw [Tile.Construction.Frames.FrozenBgateSides.key_other side outer e he] at h
  exact frameKey_dir _ e l h hb

/-- A BF-namespace face of the ORIGIN_E gate tile is its `+z` face. -/
theorem originGate_dir (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Family.OriginE.gateTile j e = some l) (hb : BFNs l) : e = zp := by
  fin_cases j <;> simp only [Tile.Construction.Family.OriginE.gateTile] at h <;>
    rcases omk_cases _ _ _ _ _ _ _ _ h with ⟨_, hz⟩ | h1 | h1 | h1 | h1 | h1
  all_goals first
    | exact hz
    | (cases h1; exact absurd hb ((Stem.lit (by decide)).not_BFNs))
    | cases h1

end GateDir

theorem cdprime_faceB (j : Fin 4) : FaceB (r5Inventory.family (.cdprime j)) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some s at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ s
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    rw [hl']
    exact (Stem.lit (by decide)).append _

theorem leg_faceB (j : Fin 4) : FaceB (r5Inventory.family (.leg j)) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .leg j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    show Tile.Construction.Family.FamiliesSmall.legFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
    intro i e l h
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.legFamily_prefix i e l h
    rw [hrest]
    exact (Stem.lit (by decide)).append _
  · rw [if_neg hj]
    intro i e l h
    change Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Family.FamiliesSmall.legFamily.gen i) e = some l at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    cases hs : Tile.Construction.Family.FamiliesSmall.legFamily.gen i
        ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            j.val)).symm e) with
    | none => simp [hs] at h
    | some s =>
      have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
      obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.legFamily_prefix i _ s hs
      have hl' : l = "c43-word-" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
        rw [← hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
      rw [hl']
      exact (Stem.lit (by decide)).append _

theorem q6d_faceB (j : Fin 4) : FaceB (r5Inventory.family (.q6d j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound
      j i e l h
  obtain ⟨p, hp⟩ := hs
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("ln[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 0 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc, Nat.toString_eq_repr, Fin.val_zero]
    rw [hl']
    exact (Stem.lit (by decide)).append _
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("lo[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 3 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc, Nat.toString_eq_repr, Fin.val_zero]
    rw [hl']
    exact (Stem.lit (by decide)).append _

theorem q6eStitch_faceB (j : Fin 4) : FaceB (r5Inventory.family (.q6eStitch j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rcases Tile.Construction.Seed.RootedNative.q6eStitch_source_prefix _ s hs with
      ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact (Stem.lit (by decide)).append _
  · rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact (Stem.lit (by decide)).append _

theorem race55_faceB (j : Fin 4) : FaceB (r5Inventory.family (.race55 j)) := by
  intro i e l h
  obtain ⟨g, _, hl⟩ := Tile.Construction.Labels.LabelOwnershipRace55.installed_sound j i e l h
  have hl0 : l = Tile.Construction.Race.Race55Source.baseSpell g.2 ++
      ("#side" ++ toString g.1.val ++ Tile.Construction.Frames.Frozen.suffix j) := by
    rw [← hl, Tile.Construction.Race.Race55Source.spell, Tile.Construction.Labels.SourceSpell.side,
        Tile.Construction.Labels.SourceSpell.suffix, Tile.Construction.Frames.Frozen.label,
      String.append_assoc]
  rcases Tile.Construction.Seed.RootedNative.race55_base_prefix g.2 with ⟨rest, hrest⟩ | ⟨rest, hrest⟩ |
      ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ <;>
    (rw [hl0, hrest]; ((repeat (first | exact Stem.lit (by decide) | apply Stem.append))))

theorem originSeal_faceB (j : Fin 4) : FaceB (r5Inventory.family (.originSeal j)) := by
  change (Tile.Construction.Family.OriginE.sealFamily j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  intro i e l h
  have hmem : (Tile.Construction.Family.OriginE.sealFamily j).gen i ∈
      (Tile.Construction.Family.OriginE.sealFamily j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.sealFamily j).gen i =
      Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 := by
    simp only [Tile.Construction.Family.OriginE.sealFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.seal0, Tile.Construction.Family.OriginE.mk] at hs
  split_ifs at hs <;> simp only [reduceCtorEq, Option.some.injEq] at hs <;> subst hs
  · have hl' : l = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    rw [hl']
    exact (Stem.lit (by decide)).append _
  · have hl' : l = "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    rw [hl']
    exact (Stem.lit (by decide)).append _

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_faceB (j : Fin 4) :
    FaceB (r5Inventory.family (.originProbeRace j)) := by
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hs
  obtain ⟨s0, _, hs0⟩ := hs
  have hl' : l = "WRITER_ORIGIN_E:" ++ (s0 ++ (if j.val =
      0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  rw [hl']
  exact (Stem.lit (by decide)).append _

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_faceB (j : Fin 4) : FaceB (r5Inventory.family (.originRetCd j)) := by
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hs
  obtain ⟨s0, _, hs0⟩ := hs
  have hl' : l = "WRITER_ORIGIN_E:" ++ (s0 ++ (if j.val =
      0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  rw [hl']
  exact (Stem.lit (by decide)).append _

set_option backward.isDefEq.respectTransparency false in
theorem fup_faceB (side : Fin 4) : FaceB (r5Inventory.family (.fup side)) := by
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn (fun _ ℓ => Stem ℓ)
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
  exact (Stem.lit (by decide)).append _

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Select.SkipRows (NoByte replace_of_noByte replace_one_of_noByte)

/-- The exact side rename of a `c43-r1-BF0` literal whose tail has no `B`. -/
theorem fan_side_bf_aux (side : Fin 4) (T : String)
    (h0 : 0 < ("c43-r1-" ++ ("BF0" ++ T)).utf8ByteSize)
    (hA : NoByte 65 ("c43-r1-" ++ ("BF0" ++ T))) (hT0 : 0 < T.utf8ByteSize)
    (hB : NoByte 66 T) :
    Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-" ++ ("BF0" ++ T)) =
      "c43-r1-BF" ++ toString side.val ++ T := by
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  have hmerge : ("c43-r1-" : String) ++ ("BF" ++ toString side.val) =
      "c43-r1-BF" ++ toString side.val := by
    rw [← String.append_assoc, show ("c43-r1-" ++ "BF" : String) = "c43-r1-BF" by decide]
  rw [replace_of_noByte ("c43-r1-" ++ ("BF0" ++ T)) "FAN0" ("FAN" ++ toString side.val)
      (by decide) h0 1 (by decide) 65 (by decide) hA,
    replace_one_of_noByte "c43-r1-" "BF0" T ("BF" ++ toString side.val) (by decide)
      (by decide) hT0 (by decide) 66 (by decide) (by decide) hB, hmerge]

/-- The exact side rename of a BF handoff. -/
theorem fan_side_bf (side : Fin 4) (T : String) (hT : T ∈ bfTails) :
    Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-" ++ ("BF0" ++ T)) =
      "c43-r1-BF" ++ toString side.val ++ T := by
  simp only [bfTails, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fan_side_bf_aux side _ (by decide) (by decide) (by decide) (by decide)

end Fan

set_option backward.isDefEq.respectTransparency false in
theorem retBase_faceB (hret : RetCodebookBF) : FaceB
    Tile.Construction.Return.SourceDecomposition.base := by
  intro i e l h
  cases i with
  | inl i =>
    change Tile.Construction.Return.SourceDecomposition.native255.gen i e = some l at h
    simp only [Tile.Construction.Return.SourceDecomposition.native255,
        Tile.Construction.Family.Family.map, Function.comp_apply,
      GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨k, _, hk⟩ := h
    rw [← hk]
    exact Stem.lit (hret k).1
  | inr i =>
    change Tile.Construction.Return.SourceDecomposition.repair194.gen i e = some l at h
    obtain ⟨k, hl⟩ := Tile.Construction.Seed.RootedNative.repair194_exists_k i e l h
    rw [hl, show Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" from rfl]
    exact (Stem.lit (hret k).2).append _

set_option backward.isDefEq.respectTransparency false in
theorem ret_faceB (hret : RetCodebookBF) (j : Fin 4) : FaceB (r5Inventory.family (.ret j)) := by
  change (Tile.Construction.Return.Side.retFamily j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [show Tile.Construction.Return.Side.retFamily j =
      Tile.Construction.Frames.Frozen.family j Tile.Construction.Return.SourceDecomposition.base
    from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  rw [← hl]
  exact (retBase_faceB hret i _ k hk).label j

set_option backward.isDefEq.respectTransparency false in
theorem sideBase_faceB (hret : RetCodebookBF) (s : Fin 4) :
    FaceB (Tile.Construction.Return.Side.sideBase s) := by
  intro i e l h
  simp only [Tile.Construction.Return.Side.sideBase, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    Tile.Construction.Return.Side.sideTile, Option.map_eq_some_iff] at h
  obtain ⟨k0, hk0, hl⟩ := h
  obtain ⟨k, hkeq⟩ := Tile.Construction.Seed.RootedNative.repair194_exists_k i _ k0 hk0
  have hno := Tile.Construction.Seed.RootedNative.stripDriver_no_hash k
  have hsplit : Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" := rfl
  obtain ⟨tail', htail'⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) "#side0" "#side0"
      ("#side" ++ toString s.val) (by decide) hno
  rw [← hl]
  unfold Tile.Construction.Return.Side.sideLabel
  rw [hkeq, hsplit, htail']
  exact (Stem.lit (hret k).2).append _

set_option backward.isDefEq.respectTransparency false in
theorem retSide_faceB (hret : RetCodebookBF) (s : Fin 3) (j : Fin 4) :
    FaceB (r5Inventory.family (.retSide s j)) := by
  change (Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId s)
      j).FaceLabelsIn
    (fun _ ℓ => Stem ℓ)
  rw [show Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId s) j =
      Tile.Construction.Frames.Frozen.family j (Tile.Construction.Return.Side.sideBase
          (Tile.Construction.Return.Side.sideOfId s))
      from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  rw [← hl]
  exact (sideBase_faceB hret (Tile.Construction.Return.Side.sideOfId s) i _ k hk).label j

/-- **The stronger form.** The only non-SELECT families with any `c43-r1-BF` label are
BGATE, BGATE_SIDE, ORIGIN_E_GATE and FAN; every other family has none. -/
theorem no_bf_outside (hq6e : Q6ECodebookBF) (hret : RetCodebookBF)
    (f : Tile.Construction.Labels.Inventory.Fam) (hf : ∀ s, f ≠ .cbp s) (hb : ∀ j, f ≠ .bgate j)
    (hbs : ∀ s o, f ≠ .bgateSide s o) (hg : ∀ j, f ≠ .originGate j) (hfan : ∀ s, f ≠ .fan s) :
    NoBF (Tile.Construction.Labels.Inventory.r5Inventory.family f) := by
  cases f with
  | cbp s => exact absurd rfl (hf s)
  | bgate j => exact absurd rfl (hb j)
  | bgateSide side outer => exact absurd rfl (hbs side outer)
  | originGate j => exact absurd rfl (hg j)
  | fan side => exact absurd rfl (hfan side)
  | cdprime j => exact (cdprime_faceB j).noBF
  | drp j => exact (drp_faceB j).noBF
  | f j => exact (f_faceB j).noBF
  | fup side => exact (fup_faceB side).noBF
  | leg j => exact (leg_faceB j).noBF
  | originProbeRace j => exact (originProbeRace_faceB j).noBF
  | originRetCd j => exact (originRetCd_faceB j).noBF
  | originSeal j => exact (originSeal_faceB j).noBF
  | q6d j => exact (q6d_faceB j).noBF
  | q6eStitch j => exact (q6eStitch_faceB j).noBF
  | q6e j => exact q6e_noBF hq6e j
  | race55 j => exact (race55_faceB j).noBF
  | ret j => exact (ret_faceB hret j).noBF
  | retSide side j => exact (retSide_faceB hret side j).noBF
  | seed => exact seed_faceB.noBF
  | z10b j => exact (z10b_faceB j).noBF

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft cbp_native_class replace_keep replace_hit NoStartIn)

theorem BStem.lit {ℓ : String} (h : BSep ℓ) : BStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem BStem.append {ℓ : String} (h : BStem ℓ) (x : String) : BStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem BStem.not_BFNs {ℓ : String} (h : BStem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  rcases List.prefix_or_prefix_of_prefix hb (prefix_append_str p rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

theorem DigitBF.inj {k k' : Fin 4} {ℓ : String} (h : DigitBF k ℓ) (h' : DigitBF k' ℓ) :
    k = k' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  have h1 : (bfStem ++ toString k.val).toList <+: ℓ.toList := by
    rw [hr]; exact prefix_append_str _ _
  have h2 : (bfStem ++ toString k'.val).toList <+: ℓ.toList := by
    rw [hr']; exact prefix_append_str _ _
  have hlen : (bfStem ++ toString k.val).toList.length ≤
      (bfStem ++ toString k'.val).toList.length := by
    fin_cases k <;> fin_cases k' <;> decide
  have := List.prefix_of_prefix_length_le h1 h2 hlen
  revert this
  fin_cases k <;> fin_cases k' <;> decide

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

theorem noStart_BFk_FUP0 (k : Fin 4) : NoStartIn (bfStem ++ toString k.val) "FUP0" := by
  fin_cases k <;> decide

theorem lit_two_replace_b (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : BSep L) :
    BStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem sideSpell_class (k : Fin 4) (x : String) (hx : CBPNative x) :
    DigitBF k (sideSpell k x) ∨ BStem (sideSpell k x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · left
    have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString k.val ++ t1) =
        (bfStem ++ toString k.val) ++ t1 := by
      simp only [bfStem, ← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep (bfStem ++ toString k.val) t1 "FUP0"
      ("FUP" ++ toString k.val) (by decide) (noStart_BFk_FUP0 k)
    rw [h2]
    exact ⟨t2, rfl⟩
  · right
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString k.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString k.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString k.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    right
    exact lit_two_replace_b _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem invalid_class (k : Fin 4) (n : Nat) :
    BStem (sideSpell k ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString k.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString k.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- **Station spellings of side `k`** are in the side-`k` namespace or separated from it
(given the codebook certificate `CBPCodebookNamespaced`). -/
theorem spell_class (hcb : CBPCodebookNamespaced) (k : Fin 4) (l : Bool × Label) :
    DigitBF k (spell k l) ∨ BStem (spell k l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact Or.inr (invalid_class k l.2.1)
  | some x => exact sideSpell_class k x (cbp_native_class hcb l.1 l.2 x h)

/-- **Keyed-route spellings of side `k`** are in the side-`k` namespace or separated. -/
theorem route_class (k : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    DigitBF k (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) ∨
      BStem (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) := by
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key
    case align =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case pace =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case fup =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "FUP"),
        show ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" by decide]
      exact BStem.append (BStem.lit (by decide)) _
    case bterm =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc,
          String.empty_append]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "north[north17[base,lo["),
        show ("c43-r1-" : String) ++ "north[north17[base,lo[" = "c43-r1-north[north17[base,lo["
          by decide]
      exact BStem.append (BStem.lit (by decide)) _
  all_goals
    left
    exact ⟨_, by simp only [Tile.Construction.Family.SelectKeyedRoute.spell, bfStem,
      Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]; rfl⟩

end CBPGrammar

/-- **Every face label of the installed CBP family of side `k`** is in the side-`k`
namespace or separated from `c43-r1-BF` (frames only append). -/
theorem cbp_face_class (hcb : CBPCodebookNamespaced) (k : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).FaceLabelsIn
      (fun _ ℓ => DigitBF k ℓ ∨ BStem ℓ) := by
  intro i e l h
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound k i e l h
  have hcls : DigitBF k s ∨ BStem s := by
    rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
    · exact spell_class hcb k g
    · exact route_class k parity key p
  unfold Tile.Construction.Frames.Frozen.label
  rcases hcls with h1 | h1
  · exact Or.inl (h1.append _)
  · exact Or.inr (h1.append _)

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

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Tower.StarTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Tower.StarTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

/-- **Lemma ST, inclusion form.** -/
theorem star_fibre_subset_seam (e : Direction 3) (g : String)
    (hN : ∀ u ∈ N, u e ≠ some g) :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) := by
  intro t ht
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre] at ht
  rcases Finset.mem_union.mp ht with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · obtain ⟨hmem, hface⟩ := (mem_newFibre e (some g) t).mp h
    exact absurd hface (hN t hmem)

/-- Rendering keeps every character of the untagged string. -/
theorem render_char (s : String) (t : Fin 4) (n : Nat) (c : Char)
    (h : s.toList[n]? = some c) : (Tile.Construction.Family.F0DelayTagged.render
        (s, t)).toList[n]? = some c := by
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact char_append _ _ n c (char_append _ _ n c h)

theorem resetStart_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [String.append_assoc]
  exact char_append _ _ 7 'r' (by decide)

theorem gateBase_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  simp only [String.append_assoc]
  exact char_append _ _ 7 'n' (by decide)

theorem tailFork_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [String.append_assoc]
  exact char_append _ _ 7 'r' (by decide)

/-- The final boundary label of a repaired deposit path. -/
theorem final_boundary_char (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d, l)) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j).toList[7]? =
        some 'r' ∨
      (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j).toList[7]? =
          some 'n' := by
  obtain ⟨ph, b, f, z, hk⟩ := key_deposit a
  rw [hk] at hf
  cases z
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    left
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
          Tile.Construction.Family.FrameAction.tagAdd,
          Tile.Construction.Passes.Delay.Spelling.spell]
    exact render_char _ _ 7 'r' (tailFork_char _ _ _)
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    right
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    exact render_char _ _ 7 'n' (gateBase_char _ _)

/-- **Every face label of a fresh deposit tile** is a fresh label (`'!'` first) or a
boundary label spelled `c43-r1-r…` or `c43-r1-n…`. -/
theorem N_label_head (u : PhysicalTile 3 String) (hu : u ∈ N) (e : Direction 3) (g : String)
    (h : u e = some g) :
    g.toList[0]? = some '!' ∨ g.toList[7]? = some 'r' ∨ g.toList[7]? = some 'n' := by
  obtain ⟨a, j, i, rfl⟩ := (mem_N_iff u).mp hu
  rcases newTile_boundary_or_fresh a j i e g h with ⟨-, -, rfl⟩ | ⟨n, rfl⟩ | ⟨d, l, hf, -, rfl⟩
  · right; left
    rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
    exact render_char _ _ 7 'r' (resetStart_char _ _ _)
  · left
    exact freshRendered_first _ _
  · right
    exact final_boundary_char a j d l hf

/-- **No fresh deposit tile carries a `c43-r1-B…` label**, on any face. -/
theorem N_no_bf (g : String) (h0 : g.toList[0]? = some 'c') (h7 : g.toList[7]? = some 'B') :
    ∀ u ∈ N, ∀ e, u e ≠ some g := by
  intro u hu e he
  rcases N_label_head u hu e g he with h | h | h
  · rw [h0] at h; exact absurd (Option.some.inj h) (by decide)
  · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)
  · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)

/-- **CBP-namespace labels**: their U* fibre lies inside the U5 fibre, on every face. -/
theorem bf_star_fibre_subset_seam (e : Direction 3) (g : String)
    (h0 : g.toList[0]? = some 'c') (h7 : g.toList[7]? = some 'B') :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) :=
  star_fibre_subset_seam e g fun u hu => N_no_bf g h0 h7 u hu e

/-- Prefix characters of a `c43-r1-BF` label. -/
theorem bfns_chars (g : String) (h : Tile.Construction.Labels.BFNamespaceCensus.BFNs g) :
    g.toList[0]? = some 'c' ∧ g.toList[7]? = some 'B' := by
  obtain ⟨rest, hr⟩ := h
  rw [← hr]
  have hs : ("c43-r1-BF" : String).toList = ['c','4','3','-','r','1','-','B','F'] := by decide
  rw [hs]
  exact ⟨rfl, rfl⟩

/-- **Every `c43-r1-BF` label** (in particular the checked SELECT label `(4,[1])` whenever it
spells the FAN reader-start port `c43-r1-BF<d>:north[north17[base,ln[e,e:kH.out,0]]]`,
`Tile.Construction.Orientation.CertSelNativeProved.checked_tail`) has its U* fibre inside its U5
fibre on every face: no fresh deposit tile receives it. With
`Tile.Construction.Orientation.CertSelNativeProved.H4` (no non-CBP installed family carries a
checked label) and `E ⊆ U0` its U* receivers are CBP-family tiles. -/
theorem bfns_star_fibre_subset_seam (e : Direction 3) (g : String)
    (h : Tile.Construction.Labels.BFNamespaceCensus.BFNs g) :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) :=
  bf_star_fibre_subset_seam e g (bfns_chars g h).1 (bfns_chars g h).2

end Tile.Construction.Tower.StarTransfer



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

theorem retCodebookBF : Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF :=
  Tile.Construction.Return.DescriptorFacts.retCodebookBF

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Orientation.Fan
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Fan

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Fan.SpellWord (fanTok bfTok)

open Tile.Construction.Passes.Fan.SpellInj (Apart apart_ne labelName_injective)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

/-- **Every tile of the installed FAN family of side `s` is `fanTile s t`, `t` FAN-owned.** -/
theorem mem_fan_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fan s)).stock) :
    ∃ t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock, u = fanTile s t := by
  change u ∈ (Tile.Construction.Passes.Fan.String.family s).stock at hu
  obtain ⟨w, hw, rfl⟩ := (Tile.Construction.Passes.Fan.String.mem_family_iff s u).mp hu
  obtain ⟨t, ht, rfl⟩ := (Tile.Construction.Passes.Fan.String.mem_sourceFamily_iff s w).mp hw
  exact ⟨t, ht, rfl⟩

theorem labelName_fanHead (s : Fin 4) (g : Label) (hg : isBF g = false) :
    ∃ r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (fanTok s ++ r) := by
  rw [Tile.Construction.Passes.Fan.SpellWord.labelName_eq_word]
  (open Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.Spelling Tile.Construction.Labels.ReplaceChunks in (
      
          rcases g with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> simp only [isBF, Bool.true_eq_false] at hg <;>
    simp only [Tile.Construction.Passes.Fan.SpellWord.word,
        Tile.Construction.Passes.Fan.SpellWord.northWord,
        Tile.Construction.Passes.Fan.SpellWord.baseW,
      Tile.Construction.Passes.Fan.SpellWord.tupW, Tile.Construction.Passes.Fan.SpellWord.oneW,
          Tile.Construction.Passes.Fan.SpellWord.routeW,
      Tile.Construction.Passes.Fan.SpellWord.renderW, List.map_cons,
          Tile.Construction.Passes.Fan.SpellWord.pieceStr,
      Tile.Construction.Labels.ReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem labelName_bfHead (s : Fin 4) (g : Label) (hg : isBF g = true) :
    ∃ r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (bfTok s ++ r) := by
  rw [Tile.Construction.Passes.Fan.SpellWord.labelName_eq_word]
  (open Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.Spelling Tile.Construction.Labels.ReplaceChunks in (
      
          rcases g with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> simp only [isBF, Bool.false_eq_true] at hg <;>
    simp only [Tile.Construction.Passes.Fan.SpellWord.word,
        Tile.Construction.Passes.Fan.SpellWord.renderW, List.map_cons,
      Tile.Construction.Passes.Fan.SpellWord.pieceStr,
          Tile.Construction.Labels.ReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem tok_apart : ∀ s s' : Fin 4, s ≠ s' → Apart (fanTok s) (fanTok s') ∧
    Apart (bfTok s) (bfTok s') := by
  decide +kernel

theorem fan_bf_apart : ∀ s s' : Fin 4, Apart (fanTok s) (bfTok s') ∧
    Apart (bfTok s) (fanTok s') := by
  decide +kernel

theorem head_or (s : Fin 4) (g : Label) :
    ∃ T r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (T ++ r) ∧
      ((isBF g = false ∧ T = fanTok s) ∨ (isBF g = true ∧ T = bfTok s)) := by
  cases hb : isBF g
  · obtain ⟨r, hr⟩ := labelName_fanHead s g hb
    exact ⟨_, r, hr, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨r, hr⟩ := labelName_bfHead s g hb
    exact ⟨_, r, hr, Or.inr ⟨rfl, rfl⟩⟩

/-- **A framed FAN side spelling determines the side and the typed label.** -/
theorem framed_inj {s s' : Fin 4} {g g' : Label}
    (h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s)
        (Tile.Construction.Passes.Fan.String.labelName s g) =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s')
          (Tile.Construction.Passes.Fan.String.labelName s' g')) :
    s = s' ∧ g = g' := by
  by_cases hs : s = s'
  · subst hs
    exact ⟨rfl, labelName_injective s (Tile.Construction.Frames.Frozen.label_injective _ h)⟩
  · exfalso
    obtain ⟨T, r, hr, hT⟩ := head_or s g
    obtain ⟨T', r', hr', hT'⟩ := head_or s' g'
    rw [hr, hr'] at h
    unfold Tile.Construction.Frames.Frozen.label at h
    simp only [String.append_assoc] at h
    have h2 := (String.append_right_inj _).mp h
    have hA : Apart T T' := by
      rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hT' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (tok_apart s s' hs).1
      · exact (fan_bf_apart s s').1
      · exact (fan_bf_apart s s').2
      · exact (tok_apart s s' hs).2
    exact apart_ne hA _ _ h2

end Tile.Construction.Orientation.Fan



end

-- source: Tile.Construction.Passes.Out.WholeReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.FanOutGateWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.OutGateString

open Tile.Construction.Labels.StringReplaceCertificate

attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
  Tile.Construction.Family.SelectSpelling.oddPrivate

end Tile.Construction.Passes.Out.FanOutGateWhole

namespace Tile.Construction.Passes.Out.FanOutOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Exact original BF launcher spelling, including its physical frame suffix. -/
theorem launchLabel_exact (side : Fin 4) (q : Bool) :
    launchLabel side q =
      "c43-r1-BF" ++ toString side.val ++
        (if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
         else ":north[north17[base,lo[e,e:kH.out,3]]]") ++
        Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame
            side) := by
  have hspell : Tile.Construction.Passes.Fan.Spelling.spell (.bfLaunch q) =
      "c43-r1-" ++ ("BF0" ++
        (if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
         else ":north[north17[base,lo[e,e:kH.out,3]]]")) := by
    cases q <;> decide
  have htail :
      (if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
       else ":north[north17[base,lo[e,e:kH.out,3]]]") ∈
        Tile.Construction.Labels.BFNamespaceCensus.bfTails := by
    cases q <;> decide
  unfold launchLabel Tile.Construction.Frames.Frozen.label
      Tile.Construction.Passes.Fan.String.labelName
  rw [hspell, Tile.Construction.Labels.BFNamespaceCensus.fan_side_bf side _ htail]

theorem launch_digit (side : Fin 4) (q : Bool) :
    Tile.Construction.Labels.SelExhaustion.DigitBF side (launchLabel side q) := by
  refine ⟨(if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
    else ":north[north17[base,lo[e,e:kH.out,3]]]") ++
      Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame side),
          ?_⟩
  simpa only [Tile.Construction.Labels.SelExhaustion.bfStem, String.append_assoc] using
    launchLabel_exact side q

/-- Exact typed source exclusions from the installed FAN ownFamily. -/
theorem own_no_launch_zm (q : Bool) (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (ht : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    t zm ≠ some (.bfLaunch q) := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
  rcases ht with hs | hr
  · exact Tile.Construction.Passes.Fan.StructuralLaunchStation.stationFamily_noLaunch q t hs
  · exact Tile.Construction.Passes.Fan.StructuralRouteRoles.routeRoleFamily_noLaunch_zm q t hr

/-- Keep the original physical FAN tile while inverting its actual generator. -/
theorem fan_no_launch_zm (side sourceSide : Fin 4) (q : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (.fan sourceSide)).stock) :
    u zm ≠ some (launchLabel side q) := by
  intro face
  obtain ⟨t, ht, rfl⟩ := Tile.Construction.Orientation.Fan.mem_fan_stock sourceSide u hu
  unfold Tile.Construction.Orientation.Fan.fanTile at face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  have hz : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Fan.String.outerFrame
          sourceSide).val)).symm zm = zm := by
    fin_cases sourceSide <;> rfl
  rw [hz, GlueLift.liftTile_apply, Option.map_map] at face
  obtain ⟨g, hg, hgl⟩ := Option.map_eq_some_iff.mp face
  change Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame
      sourceSide)
      (Tile.Construction.Passes.Fan.String.labelName sourceSide g) =
    Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame side)
      (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q)) at hgl
  obtain ⟨rfl, rfl⟩ := Tile.Construction.Orientation.Fan.framed_inj hgl
  exact own_no_launch_zm q t ht hg

/-- Exact same U* receiver, exact original CBP side.
ForeignBF is too coarse to exclude H.out and is not used for that step. -/
theorem star_owning_proof (side : Fin 4) (q : Bool) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (launchLabel side q)) :
    u ∈ (Tile.Construction.Family.Select.physicalFamily side).stock := by
  have hbf : Tile.Construction.Labels.BFNamespaceCensus.BFNs (launchLabel side q) :=
    (launch_digit side q).BFNs
  have member := Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock, face⟩
  have old := Tile.Construction.Tower.StarTransfer.bfns_star_fibre_subset_seam
    zm (launchLabel side q) hbf member
  have fibre := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
    zm (some (launchLabel side q))
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF
      j p zm (launchLabel side q) h hbf)
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF
      j p zm (launchLabel side q) h hbf)
  rw [fibre] at old
  obtain ⟨oldstock, oldface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp old
  obtain ⟨f, hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp oldstock
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hf
  have hface : (r5Inventory.family f).gen i zm =
      some (launchLabel side q) := by
    simpa only [hi] using oldface
  by_cases hc : ∃ k : Fin 4, f = .cbp k
  · obtain ⟨k, rfl⟩ := hc
    rcases Tile.Construction.Labels.SelExhaustion.cbp_face_class
      Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced
      k i zm (launchLabel side q) hface with hd | hs
    · have hk : k = side := Tile.Construction.Labels.SelExhaustion.DigitBF.inj hd
        (launch_digit side q)
      subst k
      simpa only [r5Inventory, PartialCatalog.finalInventory,
        PartialCatalog.family, partialCatalog, Option.get] using hf
    · exact (hs.not_BFNs hbf).elim
  have hc' : ∀ k : Fin 4, f ≠ .cbp k := fun k h => hc ⟨k, h⟩
  by_cases hb : ∃ k : Fin 4, f = .bgate k
  · obtain ⟨k, rfl⟩ := hb
    exfalso
    exact (show zm ≠ zp by decide)
      (Tile.Construction.Labels.BFNamespaceCensus.bgate_dir k i zm (launchLabel side q) hface hbf)
  have hb' : ∀ k : Fin 4, f ≠ .bgate k := fun k h => hb ⟨k, h⟩
  by_cases hbs : ∃ s o : Fin 4, f = .bgateSide s o
  · obtain ⟨s, o, rfl⟩ := hbs
    have he : zm ≠ Tile.Construction.Frames.FrozenBgateSides.inputDir s o := by
      unfold Tile.Construction.Frames.FrozenBgateSides.inputDir
      generalize Tile.Construction.Frames.FrozenBgateSides.totalFrame s o = k
      fin_cases k <;> decide
    exfalso
    exact (show zm ≠ zp by decide)
      (Tile.Construction.Labels.BFNamespaceCensus.bgateSide_dir s o i zm
        (launchLabel side q) hface he hbf)
  have hbs' : ∀ s o : Fin 4, f ≠ .bgateSide s o := fun s o h => hbs ⟨s, o, h⟩
  by_cases ho : ∃ k : Fin 4, f = .originGate k
  · obtain ⟨k, rfl⟩ := ho
    change (Tile.Construction.Family.OriginE.gate k).gen i zm = some (launchLabel side q) at hface
    have hm : (Tile.Construction.Family.OriginE.gate k).gen i ∈
        (Tile.Construction.Family.OriginE.gate k).stock :=
      Tile.Construction.Family.Family.gen_mem_stock _ i
    have heq : (Tile.Construction.Family.OriginE.gate k).gen i =
        Tile.Construction.Family.OriginE.gateTile k := by
      simpa only [Tile.Construction.Family.OriginE.gate,
          Tile.Construction.Family.Family.stock_ofList,
        List.mem_toFinset, List.mem_singleton] using hm
    rw [heq] at hface
    exfalso
    exact (show zm ≠ zp by decide)
      (Tile.Construction.Labels.BFNamespaceCensus.originGate_dir k zm
        (launchLabel side q) hface hbf)
  have ho' : ∀ k : Fin 4, f ≠ .originGate k := fun k h => ho ⟨k, h⟩
  by_cases hfan : ∃ s : Fin 4, f = .fan s
  · obtain ⟨s, rfl⟩ := hfan
    exact (fan_no_launch_zm side s q u hf oldface).elim
  have hfan' : ∀ s : Fin 4, f ≠ .fan s := fun s h => hfan ⟨s, h⟩
  exact (Tile.Construction.Labels.BFNamespaceCensus.no_bf_outside
    Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
    Tile.Construction.Family.CodebookPremisesProved.retCodebookBF f hc' hb' hbs' ho' hfan'
      i zm (launchLabel side q) hface hbf).elim

end Tile.Construction.Passes.Out.FanOutOwner

namespace Tile.Construction.Passes.Out.FanOutEven

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Select.Select

open Tile.Construction.Labels.SelExhaustion (tab σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

open Tile.Construction.Select.Fibres (StockLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

end Tile.Construction.Passes.Out.FanOutEven

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

namespace Tile.Construction.Passes.Out.FanOutOddKeyed

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

end Tile.Construction.Passes.Out.FanOutOddKeyed

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.FanOutWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.FanOutWhole



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.FanOutOwner in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Labels.StringReplaceCertificate in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Labels.Inventory in
theorem solution :
    ∀ (side : Fin 4) (q : Bool) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (launchLabel side q)),
    u ∈ (Tile.Construction.Family.Select.physicalFamily side).stock :=
  @Tile.Construction.Passes.Out.FanOutOwner.star_owning_proof
end
