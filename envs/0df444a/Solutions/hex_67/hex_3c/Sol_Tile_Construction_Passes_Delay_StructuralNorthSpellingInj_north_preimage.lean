-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:10:02.171602+00:00
-- url     : https://prove2.me/submissions/0d76f7f5-6d47-46c6-b98d-ea09a9bb45ef

import Definitions.hex_ef.hex_73.Def_Tile_Construction_Passes_Delay_NorthSupportSpelling
import Definitions.hex_39.hex_4c.Def_Tile_Construction_Passes_Delay_Spelling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.SpellingFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellingFields

/-- Decimal rendering followed by a nondigit delimiter preserves both the
numeric field and its suffix, with no bound or finite check on the number. -/
theorem nat_field_inj (sep : Char) (hsep : sep.isDigit = false)
    (m n : Nat) (s t : String)
    (h : toString m ++ String.singleton sep ++ s =
      toString n ++ String.singleton sep ++ t) : m = n ∧ s = t := by
  obtain ⟨hnum,htail⟩ := string_separator_inj sep _ _ _ _
    (nat_separator_absent m sep hsep) (nat_separator_absent n sep hsep) h
  exact ⟨Nat.repr_injective hnum, htail⟩

/-- Decimal prefixes end precisely at the first nondigit, independently of
which punctuation or optional tag follows the number. -/
theorem nat_prefix_inj (m n : Nat) (s t : String)
    (hs : s.toList.takeWhile Char.isDigit = [])
    (ht : t.toList.takeWhile Char.isDigit = [])
    (h : toString m ++ s = toString n ++ t) : m = n ∧ s = t := by
  have hd (k : Nat) : ∀ c ∈ (toString k).toList, c.isDigit := by
    intro c hc
    exact Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (by simpa using hc)
  have hp := congrArg (fun a : String => a.toList.takeWhile Char.isDigit) h
  simp only [String.toList_append, List.takeWhile_append_of_pos (hd m),
    List.takeWhile_append_of_pos (hd n), hs, ht, List.append_nil] at hp
  have hnum := Nat.repr_injective (String.toList_injective hp)
  subst n
  exact ⟨rfl, (String.append_right_inj _).mp h⟩

/-- Fixed-width suffix fields, including mode suffixes, are equally recoverable. -/
theorem string_fixed_suffix_inj (a b c d : String)
    (hlen : b.toList.length = d.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj' ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

end Tile.Construction.Passes.Delay.SpellingFields



end

-- source: Tile.Construction.Passes.Delay.ControlSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ControlSpelling

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.SpellingFields

theorem bitName_inj {a b : Bool} (h : bitName a = bitName b) : a = b := by
  cases a <;> cases b <;> simp_all [bitName]

theorem bitName_no_s (b : Bool) : 's' ∉ (bitName b).toList := by
  cases b <;> decide

theorem output_fields_inj (m n : Nat) (f g a b c d : Bool)
    (h : toString m ++ (if f then "F" else "") ++ "p" ++ bitName a ++ "s" ++ bitName b =
      toString n ++ (if g then "F" else "") ++ "p" ++ bitName c ++ "s" ++ bitName d) :
    m = n ∧ f = g ∧ a = c ∧ b = d := by
  simp only [String.append_assoc] at h
  obtain ⟨hnum,htail⟩ := nat_prefix_inj m n _ _
    (by cases f <;> simp [String.toList_append, List.takeWhile])
    (by cases g <;> simp [String.toList_append, List.takeWhile]) h
  have first_char (x y z : Bool) :
      ((if x then "F" else "") ++ ("p" ++ (bitName y ++ ("s" ++ bitName z)))).toList.head? =
        some (if x then 'F' else 'p') := by
    cases x <;> simp only [Bool.false_eq_true, ↓reduceIte, String.empty_append,
      String.toList_append]
    · change (('p' :: _) : List Char).head? = some 'p'
      rfl
    · change (('F' :: _) : List Char).head? = some 'F'
      rfl
  have hhead := congrArg (fun x : String => x.toList.head?) htail
  rw [first_char, first_char] at hhead
  have hflag : f = g := by
    cases f <;> cases g <;> simp_all
  subst g
  simp only [String.append_right_inj] at htail
  have hfields : bitName a ++ String.singleton 's' ++ bitName b =
      bitName c ++ String.singleton 's' ++ bitName d := by
    simpa only [show String.singleton 's' = "s" from by decide,
      String.append_assoc] using htail
  obtain ⟨hfirst,hlast⟩ := string_separator_inj 's' _ _ _ _
    (bitName_no_s a) (bitName_no_s c) hfields
  exact ⟨hnum,rfl,bitName_inj hfirst,bitName_inj hlast⟩

/-- Actual typed state names are injective. Their decimal phase and each
Boolean field are recovered separately from source separators. -/
theorem stateName_injective : Function.Injective stateName := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  apply Subtype.ext
  cases a with
  | idle p =>
      cases b with
      | idle q =>
          simp only [stateName, String.append_right_inj] at h
          have hp := Nat.repr_injective h
          exact congrArg StateView.idle (Fin.ext hp)
      | output q first held seen =>
          have hp := congrArg (fun s : String => s.toList.take 5) h
          simp [stateName, String.toList_append, List.take_append] at hp
  | output p first held seen =>
      cases b with
      | idle q =>
          have hp := congrArg (fun s : String => s.toList.take 5) h
          simp [stateName, String.toList_append, List.take_append] at hp
      | output q first' held' seen' =>
          simp only [stateName, String.append_assoc, String.append_right_inj] at h
          obtain ⟨hp,hf,hh,hs⟩ := output_fields_inj p.val q.val
            first first' held seen held' seen' (by simpa only [String.append_assoc] using h)
          have hpq : p = q := Fin.ext hp
          subst q; subst first'; subst held'; subst seen'
          rfl

/-- Parity-prefixed state fields retain the same state identity. -/
theorem sourceStateName_injective (p : Parity) : Function.Injective (sourceStateName p) := by
  intro s t h
  apply stateName_injective
  simpa only [sourceStateName, String.append_assoc, String.append_right_inj] using h

theorem bitName_no_comma (b : Bool) : ',' ∉ (bitName b).toList := by
  cases b <;> decide

/-- Control names contain no tuple separator. This is a symbolic character
exclusion, not a finite check over the valid control-state subtype. -/
theorem stateName_no_comma (s : DState) : ',' ∉ (stateName s).toList := by
  rcases s with ⟨s,hs⟩
  cases s with
  | idle p =>
      have hn : ',' ∉ Nat.toDigits 10 p.val := by
        simpa using nat_separator_absent p.val ',' (by decide)
      simp [stateName, String.toList_append, hn]
  | output p f held seen =>
      have hn : ',' ∉ Nat.toDigits 10 p.val := by
        simpa using nat_separator_absent p.val ',' (by decide)
      cases f <;> simp [stateName, String.toList_append, hn, bitName_no_comma]

theorem sourceStateName_no_comma (p : Parity) (s : DState) :
    ',' ∉ (sourceStateName p s).toList := by
  cases p <;> simp [sourceStateName, String.toList_append, stateName_no_comma]

open Tile.Construction.Passes.Delay.WestSpelling

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling (transitionTuple)

end Tile.Construction.Passes.Delay.ControlSpelling



end

-- source: Tile.Construction.Passes.Delay.NorthSupportSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingTags

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

/-- Every symbolic payload is skipped by the fixed constructor-header parser. -/
theorem spellingTag_portSpell (a : NorthPort) :
    spellingTag (portSpell a) = (portTag a).toList := by
  cases a <;> dsimp only [spellingTag,portSpell,northBase,portTag] <;>
    simp [String.toList_append]

/-- Equal north spellings must belong to the same source constructor class. -/
theorem portSpell_tag (a b : NorthPort) (h : portSpell a = portSpell b) :
    portTag a = portTag b := by
  have ht := congrArg spellingTag h
  rw [spellingTag_portSpell,spellingTag_portSpell] at ht
  exact String.toList_injective ht

end Tile.Construction.Passes.Delay.StructuralNorthSpellingTags

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingFields

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

open Tile.Construction.Passes.Delay.WestSpelling (paritySpell bitSpell)

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.ControlSpelling

theorem comma_fields (a b c d : String)
    (ha : ',' ∉ a.toList) (hc : ',' ∉ c.toList)
    (h : a ++ ("," ++ b) = c ++ ("," ++ d)) : a = c ∧ b = d := by
  apply string_separator_inj ',' a b c d ha hc
  simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using h

theorem parity_no_comma (p : Parity) : ',' ∉ (paritySpell p).toList := by
  cases p <;> decide

theorem parity_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> simp_all [paritySpell]

theorem bit_no_comma (b : Bool) : ',' ∉ (bitSpell b).toList := by
  cases b <;> decide

theorem bit_inj {a b : Bool} (h : bitSpell a = bitSpell b) : a = b := by
  cases a <;> cases b <;> simp_all [bitSpell]

/-- State payloads recover parity and the complete source state. -/
theorem state_only_inj (p q : Parity) (s t : DState)
    (h : paritySpell p ++ ("," ++ sourceStateName p s) =
      paritySpell q ++ ("," ++ sourceStateName q t)) : p = q ∧ s = t := by
  obtain ⟨hp,hs⟩ := comma_fields _ _ _ _ (parity_no_comma p) (parity_no_comma q) h
  have hp' := parity_inj hp
  subst q
  exact ⟨rfl,sourceStateName_injective p hs⟩

/-- A state payload followed by an arbitrary extra field has a unique split. -/
theorem state_fields_inj (p q : Parity) (s t : DState) (a b : String)
    (h : paritySpell p ++ ("," ++ (sourceStateName p s ++ ("," ++ a))) =
      paritySpell q ++ ("," ++ (sourceStateName q t ++ ("," ++ b)))) :
    p = q ∧ s = t ∧ a = b := by
  obtain ⟨hp,hs⟩ := comma_fields _ _ _ _ (parity_no_comma p) (parity_no_comma q) h
  have hp' := parity_inj hp
  subst q
  obtain ⟨hs,hab⟩ := comma_fields _ _ _ _
    (sourceStateName_no_comma p s) (sourceStateName_no_comma p t) hs
  exact ⟨rfl,sourceStateName_injective p hs,hab⟩

/-- All five transition fields and a following field split uniquely. This
extends the existing transitionTuple inversion without changing its domain. -/
theorem transition_fields_inj (tr tr' : Transition) (a b : String)
    (h : transitionTuple tr ++ ("," ++ a) = transitionTuple tr' ++ ("," ++ b)) :
    tr = tr' ∧ a = b := by
  rcases tr with ⟨p,s,r,w,n⟩
  rcases tr' with ⟨p',s',r',w',n'⟩
  simp only [transitionTuple,String.append_assoc] at h
  obtain ⟨hp,h1⟩ := comma_fields _ _ _ _ (parity_no_comma p) (parity_no_comma p') h
  have hp' := parity_inj hp
  subst p'
  obtain ⟨hs,h2⟩ := comma_fields _ _ _ _
    (sourceStateName_no_comma p s) (sourceStateName_no_comma p s') h1
  have hs' := sourceStateName_injective p hs
  subst s'
  obtain ⟨hr,h3⟩ := comma_fields _ _ _ _ (bit_no_comma r) (bit_no_comma r') h2
  have hr' := bit_inj hr
  subst r'
  obtain ⟨hw,h4⟩ := comma_fields _ _ _ _ (bit_no_comma w) (bit_no_comma w') h3
  have hw' := bit_inj hw
  subst w'
  obtain ⟨hn,hab⟩ := comma_fields _ _ _ _
    (sourceStateName_no_comma p n) (sourceStateName_no_comma p n') h4
  have hn' := sourceStateName_injective p hn
  subst n'
  exact ⟨rfl,hab⟩

end Tile.Construction.Passes.Delay.StructuralNorthSpellingFields

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

open Tile.Construction.Passes.Delay.StructuralNorthSpellingTags

open Tile.Construction.Passes.Delay.StructuralNorthSpellingFields

open Tile.Construction.Passes.Delay.SpellingFields

theorem portSpell_injective : Function.Injective portSpell := by
  intro a b h
  have ht := portSpell_tag a b h
  cases a <;> cases b <;> simp [portTag] at ht
  all_goals dsimp only [portSpell,northBase] at h
  all_goals simp only [String.append_left_inj,String.append_right_inj] at h
  all_goals simp only [String.append_assoc,String.append_right_inj] at h
  case lo.lo p s n q t m =>
    obtain ⟨rfl,rfl,hn⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.lo p s) (Nat.repr_injective hn)
  case ln.ln p s n q t m =>
    obtain ⟨rfl,rfl,hn⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.ln p s) (Fin.ext (Nat.repr_injective hn))
  case bi.bi p s q t =>
    obtain ⟨rfl,rfl⟩ := state_only_inj p q s t h
    rfl
  case cp.cp p s q t =>
    obtain ⟨rfl,rfl⟩ := state_only_inj p q s t h
    rfl
  case branch.branch p s r q t u =>
    obtain ⟨rfl,rfl,hr⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.branch p s) (bit_inj hr)
  case q.q p s r q t u =>
    obtain ⟨rfl,rfl,hr⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.q p s) (bit_inj hr)
  case d.d p s r q t u =>
    obtain ⟨rfl,rfl,hr⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.d p s) (bit_inj hr)
  case sa.sa p s r q t u =>
    obtain ⟨rfl,rfl,hr⟩ := state_fields_inj p q s t _ _ h
    exact congrArg (NorthPort.sa p s) (bit_inj hr)
  case store.store tr e tr' e' =>
    obtain ⟨rfl,he⟩ := transition_fields_inj tr tr' _ _ h
    have he' : e = e' := by cases e <;> cases e' <;> simp_all [storeEdgeSpell]
    exact congrArg (NorthPort.store tr) he'
  case northPath.northPath tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.northPath tr) (Nat.repr_injective hn)
  case evenJog.evenJog tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.evenJog tr) (Fin.ext (Nat.repr_injective hn))
  case evenDrop.evenDrop tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.evenDrop tr) (Fin.ext (Nat.repr_injective hn))
  case oddRepair.oddRepair tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.oddRepair tr) (Nat.repr_injective hn)
  case returnPath.returnPath tr n tr' m =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    exact congrArg (NorthPort.returnPath tr) (Nat.repr_injective hn)
  case bridge.bridge tr n out tr' m out' =>
    obtain ⟨rfl,hn⟩ := transition_fields_inj tr tr' _ _ h
    have hh : toString n.val ++ String.singleton ',' ++ (if out then "out" else "in") =
        toString m.val ++ String.singleton ',' ++ (if out' then "out" else "in") := by
      simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using hn
    obtain ⟨hi,hout⟩ := nat_field_inj ',' (by decide) n.val m.val _ _ hh
    have hi' : n = m := Fin.ext hi
    have ho : out = out' := by cases out <;> cases out' <;> simp_all
    subst m; subst out'
    rfl

/-- The mode suffix is disjoint from the constructor payload and has fixed width. -/
theorem spell_inj (μ ν : Mode) (a b : NorthPort) (h : spell μ a = spell ν b) :
    μ = ν ∧ a = b := by
  obtain ⟨hp,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by cases μ <;> cases ν <;> rfl) h
  have hm' : μ = ν := by
    cases μ <;> cases ν <;> simp_all [Tile.Construction.Passes.Delay.WestSpelling.modeSpell]
  have hp' : portSpell a = portSpell b := (String.append_left_inj "~").mp hp
  exact ⟨hm',portSpell_injective hp'⟩

end Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

theorem north_prefix (μ : Mode) (a : NorthPort) :
    (spell μ a).toList.take 13 = "c43-r1-north[".toList := by
  cases a <;> dsimp only [spell,portSpell,northBase] <;>
    simp [String.toList_append]

/-- A north query has only its corresponding typed north preimage. This is
not a global inverse for the full label alphabet. -/
theorem north_preimage_proof (g : Label) (μ : Mode) (a : NorthPort)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = spell μ a) : g = .north μ a := by
  have hp := congrArg (fun x : String => x.toList.take 13) h
  rw [north_prefix] at hp
  cases g with
  | north ν b =>
      obtain ⟨rfl,rfl⟩ := spell_inj ν μ b a h
      rfl
  | guide ν p s b =>
      cases b <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase,
            guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | excursion ν p k b =>
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase]
          at hp <;>
        simp [String.toList_append] at hp
  | resetStart ν p k =>
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase,
          resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | west b =>
      rcases b with ⟨ν,p,k,b⟩
      cases b <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase,
            Tile.Construction.Passes.Delay.WestSpelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.portSpell] at hp <;>
        simp [String.toList_append] at hp
  | route ν p k b =>
      cases b <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell, northBase,
            Tile.Construction.Passes.Delay.Spelling.routeSpell,
            Tile.Construction.Passes.Delay.Spelling.routePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | gate ν =>
      have hs := congrArg (fun x : String => x.toList.reverse.head?) h
      cases μ <;> cases ν <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell,
            Tile.Construction.Passes.Delay.Spelling.gateSpell,
            Tile.Construction.Passes.Delay.WestSpelling.modeSpell] at hs <;>
        simp [String.toList_append, List.reverse_append] at hs

end Tile.Construction.Passes.Delay.StructuralNorthSpellingInj



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.StructuralNorthSpellingInj in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.NorthSpelling in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.NorthSpelling in
open Tile.Construction.Passes.Delay.WestSpelling (paritySpell bitSpell) in
open Tile.Construction.Passes.Delay.SpellingFields in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.NorthSpelling in
open Tile.Construction.Passes.Delay.SpellingFields in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.NorthSpelling in
theorem solution :
    ∀ (g : Label) (μ : Mode) (a : NorthPort)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = spell μ a),
    g = .north μ a :=
  @Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage_proof
end
