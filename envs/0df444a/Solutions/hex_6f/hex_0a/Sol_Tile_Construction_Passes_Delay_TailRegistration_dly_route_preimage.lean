-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.TailRegistration.dly_route_preimage
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:42:53.463149+00:00
-- url     : https://prove2.me/submissions/3553549f-cdca-4e7a-b0d2-70094abfe7de

import Definitions.hex_a2.hex_85.Def_Tile_Construction_Passes_Delay_TailRegistration
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_3a.hex_44.Thm_Tile_Construction_Passes_Delay_DepositSignature_noAt_taggedSpell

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

/-- A decimal prefix cannot begin with a nondigit constructor tag. -/
theorem nat_start_ne (n : Nat) (s t : String) (c : Char)
    (hc : c.isDigit = false) :
    toString n ++ s ≠ String.singleton c ++ t := by
  intro h
  have hp := congrArg (fun x : String => x.toList.takeWhile Char.isDigit) h
  have hd : ∀ d ∈ (toString n).toList, d.isDigit := by
    intro d hh
    exact Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (by simpa using hh)
  simp only [String.toList_append, String.toList_singleton,
    List.takeWhile_append_of_pos hd, List.singleton_append, List.takeWhile_cons,
    hc, Bool.false_eq_true, ↓reduceIte] at hp
  have he : (toString n).toList = [] := (List.append_eq_nil_iff.mp hp).1
  have hn : (toString n).toList ≠ [] := by simp
  exact hn he

end Tile.Construction.Passes.Delay.SpellingFields



end

-- source: Tile.Construction.Passes.Delay.KeySpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.KeySpelling

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.WestSpelling

open Tile.Construction.Passes.Delay.SpellingFields

theorem optional_marker_mem (c marker : Char) (b : Bool) :
    c ∈ (if b then String.singleton marker else "").toList ↔ b = true ∧ c = marker := by
  cases b <;> simp [String.toList_singleton]

theorem flags_inj (f z f' z' : Bool)
    (h : (if f then "F" else "") ++ (if z then "Z" else "") =
      (if f' then "F" else "") ++ (if z' then "Z" else "")) :
    f = f' ∧ z = z' := by
  have hm (c : Char) := congrArg (fun s : String => c ∈ s.toList) h
  have hF := hm 'F'
  have hZ := hm 'Z'
  have hfchar : "F" = String.singleton 'F' := by decide
  have hzchar : "Z" = String.singleton 'Z' := by decide
  simp only [hfchar, hzchar, String.toList_append, List.mem_append,
    optional_marker_mem] at hF hZ
  have hf : (f = true) = (f' = true) := by simpa using hF
  have hz : (z = true) = (z' = true) := by simpa using hZ
  exact ⟨Bool.eq_iff_iff.mpr (Iff.of_eq hf), Bool.eq_iff_iff.mpr (Iff.of_eq hz)⟩

theorem bitSpell_length (b : Bool) : (bitSpell b).toList.length = 1 := by
  cases b <;> decide

theorem bitSpell_inj {b c : Bool} (h : bitSpell b = bitSpell c) : b = c := by
  cases b <;> cases c <;> simp_all [bitSpell]

theorem deposit_inj (n m : Nat) (b f z b' f' z' : Bool)
    (h : toString n ++ "b" ++ bitSpell b ++ (if f then "F" else "") ++ (if z then "Z" else "") =
      toString m ++ "b" ++ bitSpell b' ++ (if f' then "F" else "") ++ (if z' then "Z" else "")) :
    n = m ∧ b = b' ∧ f = f' ∧ z = z' := by
  have hnum : toString n ++ String.singleton 'b' ++
      (bitSpell b ++ ((if f then "F" else "") ++ (if z then "Z" else ""))) =
      toString m ++ String.singleton 'b' ++
      (bitSpell b' ++ ((if f' then "F" else "") ++ (if z' then "Z" else ""))) := by
    simpa only [show String.singleton 'b' = "b" from by decide, String.append_assoc] using h
  obtain ⟨hn,htail⟩ := nat_field_inj 'b' (by decide) n m _ _ hnum
  obtain ⟨hb,hflags⟩ := string_fixed_prefix_inj _ _ _ _
    (by rw [bitSpell_length,bitSpell_length]) htail
  obtain ⟨hf,hz⟩ := flags_inj f z f' z' hflags
  exact ⟨hn,bitSpell_inj hb,hf,hz⟩

/-- Reset-key spelling is injective by its constructor prefix, decimal phase,
one-character bit, and separate F/Z marker membership. -/
theorem keySpell_injective : Function.Injective keySpell := by
  intro a b h
  cases a with
  | idle n =>
      cases b with
      | idle m =>
          simp only [keySpell, String.append_right_inj] at h
          exact congrArg DKey.idle (Nat.repr_injective h)
      | deposit m bit first final =>
          have hp := congrArg (fun s : String => s.toList.take 4) h
          simp [keySpell,String.toList_append,List.take_append] at hp
      | dormant =>
          have hp := congrArg (fun s : String => s.toList.take 4) h
          simp [keySpell,String.toList_append,List.take_append] at hp
  | deposit n bit first final =>
      cases b with
      | idle m =>
          have hp := congrArg (fun s : String => s.toList.take 4) h
          simp [keySpell,String.toList_append,List.take_append] at hp
      | deposit m bit' first' final' =>
          simp only [keySpell,String.append_assoc,String.append_right_inj] at h
          obtain ⟨hn,hb,hf,hz⟩ := deposit_inj n m bit first final bit' first' final'
            (by simpa only [String.append_assoc] using h)
          subst m; subst bit'; subst first'; subst final'
          rfl
      | dormant =>
          have h' : toString n ++ ("b" ++ (bitSpell bit ++
              ((if first then "F" else "") ++ (if final then "Z" else "")))) =
              String.singleton 'o' ++ "rmant" := by
            apply (String.append_right_inj "DLYd").mp
            simpa only [keySpell,String.append_assoc,
              show "DLYd" ++ (String.singleton 'o' ++ "rmant") = "DLYdormant" from by
                  decide] using h
          exact False.elim (nat_start_ne n _ "rmant" 'o' (by decide) h')
  | dormant =>
      cases b with
      | idle m =>
          have hp := congrArg (fun s : String => s.toList.take 4) h
          simp [keySpell,String.toList_append,List.take_append] at hp
      | deposit m bit first final =>
          have h' : toString m ++ ("b" ++ (bitSpell bit ++
              ((if first then "F" else "") ++ (if final then "Z" else "")))) =
              String.singleton 'o' ++ "rmant" := by
            apply (String.append_right_inj "DLYd").mp
            simpa only [keySpell,String.append_assoc,
              show "DLYd" ++ (String.singleton 'o' ++ "rmant") = "DLYdormant" from by
                  decide] using h.symm
          exact False.elim (nat_start_ne m _ "rmant" 'o' (by decide) h')
      | dormant => rfl

end Tile.Construction.Passes.Delay.KeySpelling



end

-- source: Tile.Construction.Passes.Delay.RouteSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.RouteSpelling

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell keySpell)

open Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.KeySpelling

theorem parity_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> simp_all [paritySpell]

theorem parity_no_comma (p : Parity) : ',' ∉ (paritySpell p).toList := by
  cases p <;> decide

theorem parity_split (p q : Parity) (a b : String)
    (h : paritySpell p ++ ("," ++ a) = paritySpell q ++ ("," ++ b)) : p = q ∧ a = b := by
  have h' : paritySpell p ++ String.singleton ',' ++ a =
      paritySpell q ++ String.singleton ',' ++ b := by
    simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using h
  obtain ⟨hp,ht⟩ := string_separator_inj ',' _ _ _ _ (parity_no_comma p) (parity_no_comma q) h'
  exact ⟨parity_inj hp,ht⟩

theorem lower_inj {f g : Bool} (h : lowerName f = lowerName g) : f = g := by
  cases f <;> cases g <;> simp_all [lowerName]

theorem lower_split (f g : Bool) (a b : String)
    (h : lowerName f ++ ("," ++ a) = lowerName g ++ ("," ++ b)) : f = g ∧ a = b := by
  have ha : ',' ∉ (lowerName f).toList := by cases f <;> decide
  have hb : ',' ∉ (lowerName g).toList := by cases g <;> decide
  have h' : lowerName f ++ String.singleton ',' ++ a =
      lowerName g ++ String.singleton ',' ++ b := by
    simpa only [show String.singleton ',' = "," from by decide,String.append_assoc] using h
  obtain ⟨hf,ht⟩ := string_separator_inj ',' _ _ _ _ ha hb h'
  exact ⟨lower_inj hf,ht⟩

/-- The route-port discriminants select one constructor; its parity, optional
lower-part tag and symbolic edge number then have unique renderings. -/
theorem routePortSpell_inj (p q : Parity) (a b : RoutePort)
    (h : routePortSpell p a = routePortSpell q b) : p = q ∧ a = b := by
  have htag := congrArg (fun s : String => s.toList.take 14) h
  cases a <;> cases b <;>
    dsimp only [routePortSpell] at htag <;>
        simp [String.toList_append, List.take_append] at htag
  all_goals dsimp only [routePortSpell] at h <;>
        simp only [String.append_assoc, String.append_right_inj] at h
  case tailEdge.tailEdge i j =>
    obtain ⟨hp,hi⟩ := parity_split p q _ _ h
    have hij := Nat.repr_injective ((String.append_left_inj "]").mp hi)
    exact ⟨hp,congrArg RoutePort.tailEdge hij⟩
  case tailFork.tailFork =>
    exact ⟨parity_inj ((String.append_left_inj "]").mp h),rfl⟩
  case lowerStart.lowerStart f g =>
    obtain ⟨hp,hf⟩ := parity_split p q _ _ h
    exact ⟨hp,congrArg RoutePort.lowerStart (lower_inj ((String.append_left_inj "]").mp hf))⟩
  case upperStart.upperStart =>
    exact ⟨parity_inj ((String.append_left_inj "]").mp h),rfl⟩
  case lowerEdge.lowerEdge f i g j =>
    obtain ⟨hp,ht⟩ := parity_split p q _ _ h
    obtain ⟨hf,hi⟩ := lower_split f g _ _ ht
    have hij := Nat.repr_injective ((String.append_left_inj "]").mp hi)
    subst g; subst j
    exact ⟨hp,rfl⟩
  case headEdge.headEdge i j =>
    obtain ⟨hp,hi⟩ := parity_split p q _ _ h
    have hij := Nat.repr_injective ((String.append_left_inj "]").mp hi)
    exact ⟨hp,congrArg RoutePort.headEdge hij⟩
  case excursionEdge.excursionEdge i j =>
    obtain ⟨hp,hi⟩ := parity_split p q _ _ h
    have hij := Nat.repr_injective ((String.append_left_inj "]").mp hi)
    exact ⟨hp,congrArg RoutePort.excursionEdge hij⟩

theorem parity_no_hash (p : Parity) : '#' ∉ (paritySpell p).toList := by
  cases p <;> decide

theorem lower_no_hash (f : Bool) : '#' ∉ (if f then "first" else "middle").toList := by
  cases f <;> decide

/-- Route-port fields contain no key separator, regardless of edge number. -/
theorem routePortSpell_no_hash (p : Parity) (a : RoutePort) :
    '#' ∉ (routePortSpell p a).toList := by
  have hn (n : Nat) : '#' ∉ Nat.toDigits 10 n := by
    simpa using nat_separator_absent n '#' (by decide)
  cases a <;> dsimp only [routePortSpell] <;>
        simp [String.toList_append, parity_no_hash, lower_no_hash, hn]

theorem mode_length (μ : Mode) : (modeSpell μ).toList.length = 1 := by
  cases μ <;> decide

theorem mode_inj {μ ν : Mode} (h : modeSpell μ = modeSpell ν) : μ = ν := by
  cases μ <;> cases ν <;> simp_all [modeSpell]

/-- Exact equality of route query spellings reflects each typed address
field. The theorem is restricted to the source route constructor. -/
theorem routeSpell_inj (μ ν : Mode) (p q : Parity) (k l : DKey) (a b : RoutePort)
    (h : routeSpell μ p k a = routeSpell ν q l b) :
    μ = ν ∧ p = q ∧ k = l ∧ a = b := by
  obtain ⟨hpre,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by rw [mode_length,mode_length]) h
  have hm' := mode_inj hm
  have hkey : routePortSpell p a ++ String.singleton '#' ++ keySpell k =
      routePortSpell q b ++ String.singleton '#' ++ keySpell l := by
    have ht := (String.append_left_inj "~").mp hpre
    simpa only [show String.singleton '#' = "#" from by decide] using ht
  obtain ⟨hport,hk⟩ := string_separator_inj '#' _ _ _ _
    (routePortSpell_no_hash p a) (routePortSpell_no_hash q b) hkey
  obtain ⟨hp,ha⟩ := routePortSpell_inj p q a b hport
  exact ⟨hm',hp,keySpell_injective hk,ha⟩

theorem north_prefix (μ : Mode) (p : NorthPort) :
    (Tile.Construction.Passes.Delay.NorthSpelling.spell μ p).toList.take 8 = "c43-r1-n".toList := by
  cases p <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
                  Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
                  Tile.Construction.Passes.Delay.NorthSpelling.northBase] <;>
        simp [String.toList_append, List.take_append]

/-- A route query has a unique typed preimage even when other label
constructors are allowed. This makes no claim about pairs of unused or
dormant labels away from the queried route image. -/
theorem route_preimage (g : Label) (μ : Mode) (p : Parity) (k : DKey) (a : RoutePort)
    (h : spell g = routeSpell μ p k a) : g = .route μ p k a := by
  have h8 := congrArg (fun s : String => s.toList.take 8) h
  have h14 := congrArg (fun s : String => s.toList.take 14) h
  cases g with
  | north ν port =>
      dsimp only [spell] at h8 <;>
        simp only [north_prefix] at h8
      cases a <;> dsimp only [routeSpell, routePortSpell] at h8 <;>
        simp [String.toList_append, List.take_append] at h8
  | guide ν q next port =>
      cases port <;> cases a <;>
        dsimp only [spell, Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell, routeSpell,
            routePortSpell] at h14 <;>
        simp [String.toList_append, List.take_append] at h14
  | excursion ν q l port =>
      cases a <;> dsimp only [spell, routeSpell, routePortSpell] at h8 <;>
        simp [String.toList_append, List.take_append] at h8
  | resetStart ν q token =>
      cases a <;> dsimp only [spell, Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
                      routeSpell, routePortSpell] at h14 <;>
        simp [String.toList_append, List.take_append] at h14
  | west g =>
      rcases g with ⟨ν,q,l,port⟩
      cases port <;> cases a <;>
        dsimp only [spell, Tile.Construction.Passes.Delay.WestSpelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.portSpell, routeSpell, routePortSpell]
            at h14 <;>
        simp [String.toList_append, List.take_append] at h14
  | route ν q l port =>
      obtain ⟨hm,hp,hk,ha⟩ := routeSpell_inj ν μ q p l k port a h
      subst ν; subst q; subst l; subst port
      rfl
  | gate ν =>
      cases a <;> dsimp only [spell, gateSpell, routeSpell, routePortSpell] at h8 <;>
        simp [String.toList_append, List.take_append] at h8

end Tile.Construction.Passes.Delay.RouteSpelling



end

-- source: Tile.Construction.Passes.Delay.WestSpellingInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.WestSpelling

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.West

open Tile.Construction.Passes.Delay.SpellingFields Tile.Construction.Passes.Delay.KeySpelling

theorem parity_inj (p q : Parity) (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> simp_all [paritySpell]

theorem parity_split (p q : Parity) (a b : String)
    (h : paritySpell p ++ a = paritySpell q ++ b) : p = q ∧ a = b := by
  obtain ⟨hp,hab⟩ := string_fixed_prefix_inj _ _ _ _
    (by cases p <;> cases q <;> rfl) h
  exact ⟨parity_inj p q hp,hab⟩

theorem portSpell_inj (p q : Parity) (a b : WestPort)
    (h : portSpell p a = portSpell q b) : p = q ∧ a = b := by
  have htag := congrArg (fun s : String => s.toList.take 14) h
  cases a <;> cases b <;> dsimp only [portSpell] at htag <;>
        simp [String.toList_append] at htag
  all_goals dsimp only [portSpell] at h <;>
        simp only [String.append_assoc, String.append_right_inj] at h
  case entrance.entrance =>
    exact ⟨parity_inj p q ((String.append_left_inj "]").mp h),rfl⟩
  case edge.edge i j =>
    obtain ⟨hp,hi⟩ := parity_split p q _ _ h
    simp only [String.append_right_inj,String.append_left_inj] at hi
    exact ⟨hp,congrArg WestPort.edge (Fin.ext (Nat.repr_injective hi))⟩
  case arrive.arrive =>
    exact ⟨parity_inj p q ((String.append_left_inj "]").mp h),rfl⟩

theorem portSpell_no_hash (p : Parity) (a : WestPort) : '#' ∉ (portSpell p a).toList := by
  have hp : '#' ∉ (paritySpell p).toList := by cases p <;> decide
  have hn (n : Nat) : '#' ∉ Nat.toDigits 10 n := by
    simpa using nat_separator_absent n '#' (by decide)
  cases a <;> dsimp only [portSpell] <;>
        simp [String.toList_append, hp, hn]

/-- A west spelling identifies all four semantic fields, including its key. -/
theorem spell_injective : Function.Injective spell := by
  rintro ⟨μ,p,k,a⟩ ⟨ν,q,l,b⟩ h
  obtain ⟨hpre,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by change (modeSpell μ).toList.length = (modeSpell ν).toList.length
        cases μ <;> cases ν <;> decide) h
  have hm' : μ = ν := by cases μ <;> cases ν <;> simp_all [modeSpell]
  have hkey : portSpell p a ++ String.singleton '#' ++ keySpell k =
      portSpell q b ++ String.singleton '#' ++ keySpell l := by
    have ht := (String.append_left_inj "~").mp hpre
    simpa only [show String.singleton '#' = "#" from by decide] using ht
  obtain ⟨hport,hk⟩ := string_separator_inj '#' _ _ _ _
    (portSpell_no_hash p a) (portSpell_no_hash q b) hkey
  obtain ⟨hp,ha⟩ := portSpell_inj p q a b hport
  have hk' := keySpell_injective hk
  subst ν; subst q; subst l; subst b
  rfl

/-- A west query has no preimage in another typed label constructor. -/
theorem west_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (w : WestLabel)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = spell w) : g = .west w := by
  rcases w with ⟨μ,p,k,a⟩
  have hp := congrArg (fun x : String => x.toList.take 14) h
  cases g with
  | west v => exact congrArg Tile.Construction.Passes.Delay.Core.Label.west (spell_injective h)
  | north ν b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
            Tile.Construction.Passes.Delay.NorthSpelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
            Tile.Construction.Passes.Delay.NorthSpelling.northBase] at hp <;>
        simp [String.toList_append] at hp
  | guide ν q t b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
            Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | excursion ν q l b =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell]
                      at hp <;>
        simp [String.toList_append] at hp
  | resetStart ν q t =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
                      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | route ν q l b =>
      cases b <;> cases a <;>
        dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
            Tile.Construction.Passes.Delay.Spelling.routeSpell,
            Tile.Construction.Passes.Delay.Spelling.routePortSpell] at hp <;>
        simp [String.toList_append] at hp
  | gate ν =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, spell, portSpell,
                      Tile.Construction.Passes.Delay.Spelling.gateSpell] at hp <;>
        simp [String.toList_append] at hp

end Tile.Construction.Passes.Delay.WestSpelling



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

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

end Tile.Construction.Passes.Delay.DepositRepairLabels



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

theorem gate_namespace (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Passes.Delay.TailRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem avoid_append {s : String} (t : String) {n : Nat} {c : Char}
    (h : AvoidAt s n c) : AvoidAt (s++t) n c := by
  obtain ⟨d,hd,he⟩:=h
  exact ⟨d,hd,Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append s t n d he⟩

theorem query_avoid (g : Label) (hg : RouteQuery g) (n : Nat) (c : Char)
    (hr : ∀ p port, AvoidAt (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) n c)
    (hw : ∀ p port, AvoidAt (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port) n c) :
    AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) n c := by
  cases g with
  | route mu p key port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell]
    repeat apply avoid_append
    exact hr p port
  | west w =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell]
    repeat apply avoid_append
    exact hw w.parity w.port
  | _ => cases hg

theorem query_avoid7 (g : Label) (hg : RouteQuery g) (c : Char)
    (hc : c='n' ∨ c='s') : AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) 7 c := by
  apply query_avoid g hg
  · intro p port
    rcases hc with rfl | rfl
    all_goals cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip
  · intro p port
    rcases hc with rfl | rfl
    all_goals cases port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip

theorem query_tagged (g : Label) (hg : RouteQuery g) :
    Tile.Construction.Family.F0DelayTagged.taggedSpell
        g=(Tile.Construction.Passes.Delay.Spelling.spell g,0) := by
  cases g <;> try cases hg
  all_goals rfl

theorem typed_query_preimage (a g : Label) (hg : RouteQuery g)
    (h : Tile.Construction.Passes.Delay.Spelling.spell
        a=Tile.Construction.Passes.Delay.Spelling.spell g) : a=g := by
  cases g with
  | route mu p key port => exact Tile.Construction.Passes.Delay.RouteSpelling.route_preimage a mu p
                              key port h
  | west w => exact Tile.Construction.Passes.Delay.WestSpelling.west_preimage a w h
  | _ => cases hg

/-- The original keyed route/west spelling determines its complete typed
label and physical frame. The gate's intrinsic frame is retained in the
comparison and excluded by its actual north namespace. -/
theorem dly_route_preimage_proof (a g : Label) (hg : RouteQuery g) (j r : Fin 4)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j =
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) : a=g ∧ j=r := by
  have hr : Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell a).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell a).2+j) =
      Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+r) := by
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel] at h
    change Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell a).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell a).2+j) =
      Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+r) at h
    exact h
  obtain ⟨hb,hframe⟩:=Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _
      _ _
    (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell a)
        (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell g) hr
  have hq:=query_tagged g hg
  rw [hq] at hb hframe
  have ha : a=g := by
    cases a with
    | gate mu p =>
      have hc:=query_avoid7 g hg 'n' (Or.inl rfl)
      obtain ⟨c,hc,hpos⟩:=hc
      change Tile.Construction.Family.F0DelayTagged.gateBase mu
          p=Tile.Construction.Passes.Delay.Spelling.spell g at hb
      rw [← hb,Tile.Construction.Passes.Delay.DepositCatalogForeign.gate_namespace] at hpos
      exact False.elim (hc (Option.some.inj hpos.symm))
    | north mu port => exact typed_query_preimage _ g hg hb
    | guide mu p next port => exact typed_query_preimage _ g hg hb
    | excursion mu p key port => exact typed_query_preimage _ g hg hb
    | resetStart mu p token => exact typed_query_preimage _ g hg hb
    | west w => exact typed_query_preimage _ g hg hb
    | route mu p key port => exact typed_query_preimage _ g hg hb
  subst a
  rw [hq] at hframe
  exact ⟨rfl,by simpa only [Prod.snd,zero_add] using hframe⟩

open Tile.Construction.Prefix.EvenSourceLabels

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation Tile.Construction.Tower.History Tile.Construction.Prefix.Source

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end Tile.Construction.Passes.Delay.TailRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.TailRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
theorem solution :
    ∀ (a g : Label) (hg : RouteQuery g) (j r : Fin 4)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j =
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r),
    a=g ∧ j=r :=
  @Tile.Construction.Passes.Delay.TailRegistration.dly_route_preimage_proof
end
