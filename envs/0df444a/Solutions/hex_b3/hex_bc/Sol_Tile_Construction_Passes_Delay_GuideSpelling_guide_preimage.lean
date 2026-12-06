-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.GuideSpelling.guide_preimage
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:09:59.844918+00:00
-- url     : https://prove2.me/submissions/bd7558ad-4b5b-4e98-8101-9a7f1ab80541

import Definitions.hex_05.hex_4b.Def_Tile_Construction_Passes_Delay_GuideSpelling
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

/-- Fixed-width prefix fields can be recovered without any delimiter. -/
theorem string_fixed_prefix_inj (a b c d : String)
    (hlen : a.toList.length = c.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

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

open Tile.Construction.Passes.Delay.WestSpelling

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling (transitionTuple)

end Tile.Construction.Passes.Delay.ControlSpelling



end

-- source: Tile.Construction.Passes.Delay.GuideSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GuideSpelling

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.ControlSpelling

open Tile.Construction.Passes.Delay.WestSpelling

open Tile.Construction.Passes.Delay.NorthSpelling

theorem spell_stem (μ : Mode) (p : Parity) (s : DState) (a : GuidePort) :
    guidePortSpell μ p s a = stem p s a ++ modeSpell μ := by
  cases a <;> dsimp only [guidePortSpell,stem] <;> simp only [String.append_assoc]

theorem parity_fields (p q : Parity) (a b : String)
    (h : paritySpell p ++ ("," ++ a) = paritySpell q ++ ("," ++ b)) :
    p = q ∧ a = b := by
  obtain ⟨hp,hab⟩ := string_fixed_prefix_inj _ _ _ _
    (by cases p <;> cases q <;> rfl) h
  have hp' : p = q := by cases p <;> cases q <;> simp_all [paritySpell]
  exact ⟨hp',(String.append_right_inj ",").mp hab⟩

theorem stem_injective (p q : Parity) (s t : DState) (a b : GuidePort)
    (h : stem p s a = stem q t b) : p = q ∧ s = t ∧ a = b := by
  cases a <;> cases b
  all_goals try
    have hp := congrArg (fun x : String => x.toList.take 14) h
    dsimp only [stem] at hp
    simp [String.toList_append,List.take_append] at hp
  all_goals dsimp only [stem] at h
  all_goals simp only [String.append_right_inj,String.append_left_inj] at h
  · obtain ⟨hp,hs⟩ := parity_fields p q _ _ h
    exact ⟨hp,stateName_injective hs,rfl⟩
  · rename_i i j
    obtain ⟨hp,hrest⟩ := parity_fields p q _ _ h
    have hh : stateName s ++ String.singleton ',' ++ toString i.val =
        stateName t ++ String.singleton ',' ++ toString j.val := by
      simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using hrest
    obtain ⟨hs,hi⟩ := string_separator_inj ',' _ _ _ _
      (stateName_no_comma s) (stateName_no_comma t) hh
    exact ⟨hp,stateName_injective hs,congrArg GuidePort.edge (Fin.ext (Nat.repr_injective hi))⟩
  · obtain ⟨hp,hs⟩ := parity_fields p q _ _ h
    exact ⟨hp,stateName_injective hs,rfl⟩

/-- Guide labels have unique typed mode, parity, successor state and port. -/
theorem guidePortSpell_injective (μ ν : Mode) (p q : Parity) (s t : DState)
    (a b : GuidePort) (h : guidePortSpell μ p s a = guidePortSpell ν q t b) :
    μ = ν ∧ p = q ∧ s = t ∧ a = b := by
  rw [spell_stem,spell_stem] at h
  obtain ⟨hs,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by cases μ <;> cases ν <;> rfl) h
  have hm' : μ = ν := by cases μ <;> cases ν <;> simp_all [modeSpell]
  exact ⟨hm',stem_injective p q s t a b hs⟩

/-- Only the guide constructor can spell a queried guide label. Shared launch,
reset and gate identities remain outside this query-specific assertion. -/
theorem guide_preimage_proof (g : Label) (μ : Mode) (p : Parity) (s : DState) (a : GuidePort)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = guidePortSpell μ p s a) :
    g = .guide μ p s a := by
  have hp := congrArg (fun x : String => x.toList.take 14) h
  cases g with
  | north ν b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.portSpell, northBase, guidePortSpell]
            at hp <;>
        simp [String.toList_append] at hp
  | guide ν q t b =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := guidePortSpell_injective ν μ q p t s b a h
      rfl
  | excursion ν q k b =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, guidePortSpell]
                      at hp <;>
        simp [String.toList_append] at hp
  | resetStart ν q k =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, resetStartSpell,
                      guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | west b =>
      rcases b with ⟨ν,q,k,b⟩
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.portSpell, guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | route ν q k b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
            Tile.Construction.Passes.Delay.Spelling.routeSpell,
            Tile.Construction.Passes.Delay.Spelling.routePortSpell, guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | gate ν =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
                      Tile.Construction.Passes.Delay.Spelling.gateSpell, guidePortSpell] at hp <;>
        simp [String.toList_append] at hp

end Tile.Construction.Passes.Delay.GuideSpelling



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.GuideSpelling in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.SpellingFields in
open Tile.Construction.Passes.Delay.WestSpelling in
open Tile.Construction.Passes.Delay.NorthSpelling in
theorem solution :
    ∀ (g : Label) (μ : Mode) (p : Parity) (s : DState) (a : GuidePort)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = guidePortSpell μ p s a),
    g = .guide μ p s a :=
  @Tile.Construction.Passes.Delay.GuideSpelling.guide_preimage_proof
end
