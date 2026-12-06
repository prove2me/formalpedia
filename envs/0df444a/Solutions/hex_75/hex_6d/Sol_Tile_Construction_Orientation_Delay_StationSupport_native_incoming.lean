-- Prove2me | solution 1 for Tile.Construction.Orientation.Delay.StationSupport.native_incoming
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:24:09.883957+00:00
-- url     : https://prove2.me/submissions/5d66f6e9-5bb6-444e-915f-da89c1fd4641

import Definitions.hex_02.hex_7e.Def_Tile_Construction_Passes_Delay_NativeLaw
import Theorems.hex_67.hex_3c.Thm_Tile_Construction_Passes_Delay_StructuralNorthSpellingInj_north_preimage
import Theorems.hex_b3.hex_bc.Thm_Tile_Construction_Passes_Delay_GuideSpelling_guide_preimage
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Construction.Passes.Delay.LiveKeys
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

theorem keyOf_injective_on_live (s t : DState) (hs : (keyOf s).live = true)
    (he : keyOf s = keyOf t) : s = t := by
  rcases s with ⟨sv,sh⟩
  rcases t with ⟨tv,th⟩
  apply Subtype.ext
  cases sv with
  | idle p =>
      cases tv with
      | idle q =>
          have hp : p = q := Fin.ext (DKey.idle.inj he)
          exact congrArg StateView.idle hp
      | output q first held seen =>
          simp only [keyOf] at he
          split_ifs at he
  | output p first held seen =>
      have hn : ¬(!seen && (!held || first)) = true := by
        intro h
        simp [keyOf,h,DKey.live] at hs
      cases tv with
      | idle q => simp [keyOf,hn] at he
      | output q first' held' seen' =>
          have hn' : ¬(!seen' && (!held' || first')) = true := by
            intro h
            simp [keyOf,hn,h] at he
          simp only [keyOf,if_neg hn,if_neg hn',DKey.deposit.injEq] at he
          obtain ⟨hp,hheld,hfirst,hseen⟩ := he
          have hp' : p = q := Fin.ext hp
          have hs' : seen = seen' := by simpa using congrArg Bool.not hseen
          subst q
          subst held'
          subst first'
          subst seen'
          rfl

end Tile.Construction.Passes.Delay.Control



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

@[simp] theorem north_ne_forbidden (μ : Mode) (port : NorthPort) (w : ForbiddenLabel) :
    Label.north μ port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem guide_ne_forbidden (μ : Mode) (p : Parity) (s : DState)
    (port : GuidePort) (w : ForbiddenLabel) :
    Label.guide μ p s port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem reset_ne_forbidden (μ : Mode) (p : Parity) (k : ResetToken)
    (w : ForbiddenLabel) :
    Label.resetStart μ p k ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

theorem noForbidden_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : ∀ w, g₁ ≠ forbiddenLabel w) (h₂ : ∀ w, g₂ ≠ forbiddenLabel w) :
    NoForbidden (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

theorem noForbidden_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoForbidden (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  apply noForbidden_tile2
  · intro w; simp
  · intro w; simp

theorem noForbidden_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) : NoForbidden (readerTile μ p s b r) := by
  intro e w
  cases r <;> simp [readerTile] <;> try split_ifs <;> simp_all

theorem noForbidden_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ readerPiece μ p s b) : NoForbidden x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForbidden_readerTile μ p s b r

theorem noForbidden_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoForbidden (guideTile μ p s i) := by
  intro e w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noForbidden_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoForbidden x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForbidden_guideTile μ p s i

theorem noForbidden_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startTile μ p s b) := by
  cases p <;> exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startSecondTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (bridgeStartTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (northCornerTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoForbidden (northRunTile μ p s b i) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoForbidden x.2 := by
  cases p
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_bridgeStartTile,
      noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .even s b i
    · exact noForbidden_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_startSecondTile,
      noForbidden_bridgeStartTile, noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .odd s b i
    · exact noForbidden_oddTerminal μ .odd s b (a, t) h

theorem noForbidden_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) :
    NoForbidden (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoForbidden t := noForbidden_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_north_tile2 _ _ _ _ μ
    · simpa only [hbridge] using noForbidden_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noForbidden_changedStoreTile μ p s b q t ht

theorem noForbidden_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (returnTile μ p s b i) := by
  intro e w
  simp only [returnTile]
  split_ifs <;> simp

theorem noForbidden_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (changedReturnTile μ p s b i) := by
  intro e w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForbidden_returnTile μ p s b i e w

theorem noForbidden_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) : NoForbidden (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_changedReturnTile μ p s b i
    · exact noForbidden_north_tile2 _ _ _ _ μ
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForbidden_changedReturnTile μ p s b i

theorem noForbidden_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForbidden_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoForbidden t := by
      cases p
      · exact noForbidden_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noForbidden_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noForbidden_changedLoTile μ p s b q t ht

theorem noForbidden_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (forkTile μ p s b) := by
  intro e w
  simp only [forkTile]
  split_ifs <;> simp_all

theorem noForbidden_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoForbidden x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  · rcases List.mem_append.mp hfront with hreader | hstore
    · exact noForbidden_readerPiece μ p s b x hreader
    · exact noForbidden_nativeStorePiece μ p s b x hstore
  · exact noForbidden_nativeReturnPiece μ p s b x hreturn

theorem noForbidden_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ p s b) : NoForbidden x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact noForbidden_nativeStationPiece μ p s b x hnative
    · exact noForbidden_guidePiece μ p (delta s b).2 x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noForbidden_forkTile μ p s b

theorem stationFamily_noForbidden (e : Direction 3)
    (w : ForbiddenLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (forbiddenLabel w) := by
  obtain ⟨μ,p,s,b,q,hmem⟩ := (mem_stationFamily_stock_iff t).mp ht
  exact noForbidden_stationPiece μ p s b (q,t) hmem e w

end Tile.Construction.Passes.Delay.StationExclusion



end

-- source: Tile.Construction.Family.F0DelayTagged
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0DelayTagged

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Control

/-- Distinct mode/parity keys have distinct TRAVEL launch base spellings. -/
theorem gateBase_injective :
    Function.Injective (fun k : GateKey => gateBase k.1 k.2) := by
  intro a b h
  have hfinite : ∀ x y : GateKey,
      gateBase x.1 x.2 = gateBase y.1 y.2 → x = y := by decide
  exact hfinite a b h

/-- The source tag retains the full semantic gate identity. -/
theorem gateTagged_injective : Function.Injective gateTagged := by
  intro a b h
  apply gateBase_injective
  exact congrArg Prod.fst h

/-- The structural gate constructor uses the corresponding tagged glue. -/
@[simp] theorem taggedSpell_gate (μ : Mode) (p : Parity) :
    taggedSpell (.gate μ p) = gateTagged (μ, p) := rfl

end Tile.Construction.Family.F0DelayTagged



end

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

-- source: Tile.Construction.Passes.Delay.FaceSupport
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

/-- A serial face uses its incoming label, a bounded internal edge, or final port. -/
theorem serial_property_bounded (P : Label → Prop)
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : Label) (edge : Nat → Label) (last : Option (Direction 3 × Label))
    (hi : P incoming) (he : ∀ n, n + 1 < xs.length → P (edge n))
    (hl : ∀ d g, last = some (d,g) → P g)
    (i : Fin xs.length) (d : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge last i d = some g) : P g := by
  by_cases hin : d = Tile.Construction.Passes.Fan.StructuralGuide.toward (point xs i)
      (prior xs producer i)
  · simp only [serialTile,hin,if_true] at hf
    by_cases hz : i.val = 0
    · simp only [hz,if_true,Option.some.injEq] at hf
      exact hf ▸ hi
    · simp only [hz,if_false,Option.some.injEq] at hf
      rw [← hf]
      apply he
      have := i.isLt
      omega
  · simp only [serialTile,hin,if_false] at hf
    by_cases hn : i.val + 1 < xs.length
    · simp only [dif_pos hn] at hf
      split_ifs at hf
      cases hf
      exact he i.val hn
    · simp only [dif_neg hn] at hf
      cases hlast : last with
      | none => simp [hlast] at hf
      | some dl =>
        rcases dl with ⟨e,a⟩
        simp only [hlast] at hf
        split_ifs at hf
        cases hf
        exact hl e g hlast

end Tile.Construction.Passes.Delay.StructuralRouteDomain

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FaceSupport

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteDomain

theorem prefixFinal_implemented (μ : Mode) (p : Parity) (k : DKey)
    (d : Direction 3) (g : Label) (h : prefixFinal μ p k = some (d,g)) : Implemented g := by
  cases k with
  | idle phase => cases h; trivial
  | deposit phase bit first final => cases final <;> cases h <;> trivial
  | dormant => cases h

/-- Each route role is built only from implemented constructors. Geometry and
control validity are irrelevant to this all-face constructor invariant. -/
theorem role_implemented (μ : Mode) (p : Parity) (k : DKey)
    (r : Role k) (d : Direction 3) (g : Label) (hf : roleTile μ p k r d = some g) :
    Implemented g := by
  cases r with
  | «prefix» i =>
      simp only [roleTile,prefixTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; cases k <;> trivial
      · exact prefixFinal_implemented μ p k
  | tailFork hc =>
      simp only [roleTile,tailForkTile] at hf
      split_ifs at hf <;> cases hf <;> trivial
  | lowerFirst hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; trivial
      · intro e a h; cases h; trivial
  | lowerMiddle hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; trivial
      · intro e a h; cases h; trivial
  | west hc i =>
      simp only [roleTile,Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at hf
      cases h : Tile.Construction.Passes.Delay.West.westTile μ p k i d <;>
        simp only [h,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at hf
      subst g; trivial
  | middleFork hc =>
      simp only [roleTile,middleForkTile] at hf
      split_ifs at hf <;> cases hf <;> trivial
  | head hc i =>
      simp only [roleTile,headTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; trivial
      · intro e a h; cases h; trivial

/-- Every actual operational tile face belongs to an implemented label class. -/
theorem source_implemented (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock) (d : Direction 3)
    (g : Label) (hf : t d = some g) : Implemented g := by
  rcases (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff t).mp ht with hs | hr
  · cases g <;> try trivial
    rename_i μ p k port
    exact False.elim (Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden d
      (.excursion μ p k port) t hs hf)
  · obtain ⟨⟨⟨μ,p,s⟩,r⟩,heq⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf s.val) r = t at heq
    rw [← heq] at hf
    exact role_implemented μ p (keyOf s.val) r d g hf

end Tile.Construction.Passes.Delay.FaceSupport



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

-- source: Tile.Construction.Passes.Delay.ResetSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ResetSpelling

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

open Tile.Construction.Passes.Delay.SpellingFields

/-- A dormant source state either holds zero, or is the unique first-pass
held-one state. This classification uses validity, not a phase lookup table. -/
theorem dormant_state_cases (s : DState) (hs : keyOf s = .dormant) :
    (∃ p f, s.val = .output p f false false) ∨
      s.val = .output 0 true true false := by
  rcases s with ⟨v,hv⟩
  cases v with
  | idle p => simp [keyOf] at hs
  | output p first held seen =>
      simp only [keyOf] at hs
      split_ifs at hs with h
      · have hb : seen = false ∧ (held = false ∨ first = true) := by simpa using h
        have hz := hb.1
        have hh := hb.2
        subst seen
        rcases hh with hh | hf
        · subst held
          exact Or.inl ⟨p,first,rfl⟩
        · subst first
          by_cases hh : held = false
          · subst held
            exact Or.inl ⟨p,true,rfl⟩
          · have hb : held = true := by cases held <;> simp_all
            subst held
            have hp : p = 0 := (show outputPhase p = true ∧ p = 0 from by
              simpa [valid] using hv).2
            subst p
            exact Or.inr rfl

theorem numeric_flag_inj (m n : Nat) (f g : Bool)
    (h : toString m ++ (if f then "F" else "") =
      toString n ++ (if g then "F" else "")) : m = n ∧ f = g := by
  obtain ⟨hn,hf⟩ := nat_prefix_inj m n _ _
    (by cases f <;> simp) (by cases g <;> simp) h
  exact ⟨hn,by cases f <;> cases g <;> simp_all⟩

/-- Dormant spelling is injective on the valid dormant-state image. -/
theorem dormant_spelling_injective (s t : DState)
    (hs : keyOf s = .dormant) (ht : keyOf t = .dormant)
    (h : resetTokenSpell (.dormant s) = resetTokenSpell (.dormant t)) : s = t := by
  rcases dormant_state_cases s hs with ⟨p,f,hp⟩ | hp
  · rcases dormant_state_cases t ht with ⟨q,g,hq⟩ | hq
    · have hn : toString p.val ++ (if f then "F" else "") =
          toString q.val ++ (if g then "F" else "") := by
        simpa [resetTokenSpell,Tile.Construction.Passes.Delay.StateView.view,hp,hq,
            String.append_assoc,
          show "DLYdormantFZ" = "DLYdormant" ++ "FZ" from by decide] using h
      obtain ⟨hn,hf⟩ := numeric_flag_inj p.val q.val f g hn
      apply Subtype.ext
      rw [hp,hq,Fin.ext hn,hf]
    · have hn : toString p.val ++ (if f then "F" else "") = "FZ" := by
        have hh : "DLYdormant" ++ (toString p.val ++ (if f then "F" else "")) = "DLYdormantFZ" := by
          simpa [resetTokenSpell,Tile.Construction.Passes.Delay.StateView.view,hp,hq,
              String.append_assoc] using h
        rw [show "DLYdormantFZ" = "DLYdormant" ++ "FZ" from by decide] at hh
        exact (String.append_right_inj _).mp hh
      exact False.elim (nat_start_ne p.val _ "Z" 'F' (by decide)
        (by simpa using hn))
  · rcases dormant_state_cases t ht with ⟨q,g,hq⟩ | hq
    · have hn : toString q.val ++ (if g then "F" else "") = "FZ" := by
        have hh : "DLYdormant" ++ (toString q.val ++ (if g then "F" else "")) = "DLYdormantFZ" := by
          simpa [resetTokenSpell,Tile.Construction.Passes.Delay.StateView.view,hp,hq,
              String.append_assoc] using h.symm
        rw [show "DLYdormantFZ" = "DLYdormant" ++ "FZ" from by decide] at hh
        exact (String.append_right_inj _).mp hh
      exact False.elim (nat_start_ne q.val _ "Z" 'F' (by decide)
        (by simpa using hn))
    · exact Subtype.ext (hp.trans hq.symm)

/-- Every actual dormant token uses the dormant prefix, including the special
first-pass name. -/
theorem dormant_spelling_form (s : DState) (hs : keyOf s = .dormant) :
    ∃ suffix : String, resetTokenSpell (.dormant s) = "DLYdormant" ++ suffix := by
  rcases dormant_state_cases s hs with ⟨p,f,hp⟩ | hp
  · refine ⟨toString p.val ++ (if f then "F" else ""),?_⟩
    simp [resetTokenSpell,Tile.Construction.Passes.Delay.StateView.view,hp,String.append_assoc]
  · exact ⟨"FZ",by simp [resetTokenSpell,Tile.Construction.Passes.Delay.StateView.view,hp]⟩

theorem live_key_ne_dormant (k : DKey) (hk : k.live = true) (suffix : String) :
    Tile.Construction.Passes.Delay.WestSpelling.keySpell k ≠ "DLYdormant" ++ suffix := by
  intro h
  cases k with
  | idle n =>
      have hp := congrArg (fun x : String => x.toList.take 4) h
      dsimp only [Tile.Construction.Passes.Delay.WestSpelling.keySpell] at hp <;>
        simp [String.toList_append] at hp
  | deposit n bit first final =>
      have hn : toString n ++ ("b" ++ (Tile.Construction.Passes.Delay.WestSpelling.bitSpell bit ++
          ((if first then "F" else "") ++ (if final then "Z" else "")))) =
          String.singleton 'o' ++ ("rmant" ++ suffix) := by
        rw [show "DLYdormant" = "DLYd" ++ (String.singleton 'o' ++ "rmant") from by decide] at h
        apply (String.append_right_inj "DLYd").mp
        simpa only [Tile.Construction.Passes.Delay.WestSpelling.keySpell,String.append_assoc]
          using h
      exact nat_start_ne n _ _ 'o' (by decide) hn
  | dormant => simp [DKey.live] at hk

theorem tokenSpell_of_live (s : DState) (hs : (keyOf s).live = true) :
    resetTokenSpell (resetToken s) = Tile.Construction.Passes.Delay.WestSpelling.keySpell
        (keyOf s) := by
  cases hk : keyOf s <;> simp_all [resetToken,resetTokenSpell,DKey.live]

theorem tokenSpell_of_dormant (s : DState) (hs : keyOf s = .dormant) :
    resetTokenSpell (resetToken s) = resetTokenSpell (.dormant s) := by
  simp [resetToken,hs]

theorem live_of_ne_dormant (s : DState) (hs : keyOf s ≠ .dormant) :
    (keyOf s).live = true := by
  cases hk : keyOf s <;> simp_all [DKey.live]

/-- Actual source reset-state spelling retains all 87 control states. This is
injectivity of the source image, not of arbitrary ResetToken values. -/
theorem reset_state_spelling_injective :
    Function.Injective (fun s : DState => resetTokenSpell (resetToken s)) := by
  intro s t h
  change resetTokenSpell (resetToken s) = resetTokenSpell (resetToken t) at h
  by_cases hs : keyOf s = .dormant
  · rw [tokenSpell_of_dormant s hs] at h
    by_cases ht : keyOf t = .dormant
    · rw [tokenSpell_of_dormant t ht] at h
      exact dormant_spelling_injective s t hs ht h
    · have hl := live_of_ne_dormant t ht
      rw [tokenSpell_of_live t hl] at h
      obtain ⟨suffix,he⟩ := dormant_spelling_form s hs
      exact False.elim (live_key_ne_dormant (keyOf t) hl suffix (h.symm.trans he))
  · have hl := live_of_ne_dormant s hs
    rw [tokenSpell_of_live s hl] at h
    by_cases ht : keyOf t = .dormant
    · rw [tokenSpell_of_dormant t ht] at h
      obtain ⟨suffix,he⟩ := dormant_spelling_form t ht
      exact False.elim (live_key_ne_dormant (keyOf s) hl suffix (h.trans he))
    · have hl' := live_of_ne_dormant t ht
      rw [tokenSpell_of_live t hl'] at h
      exact keyOf_injective_on_live s t hl
          (Tile.Construction.Passes.Delay.KeySpelling.keySpell_injective h)

/-- A reset-start wire separates mode, parity and token spelling; no
injectivity of arbitrary token constructors is assumed. -/
theorem resetStart_fields (μ ν : Mode) (p q : Parity) (k l : ResetToken)
    (h : resetStartSpell μ p k = resetStartSpell ν q l) :
    μ = ν ∧ p = q ∧ resetTokenSpell k = resetTokenSpell l := by
  let stem (p : Parity) (k : ResetToken) :=
    "c43-r1-reset-start[" ++ ((Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      ("," ++ resetTokenSpell k)) ++ "]~")
  have hh : stem p k ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ =
      stem q l ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell ν := by
    dsimp only [stem,resetStartSpell] at h ⊢
    simpa only [String.append_assoc] using h
  obtain ⟨hpre,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by cases μ <;> cases ν <;> rfl) hh
  have hm' : μ = ν := by
    cases μ <;> cases ν <;> simp_all [Tile.Construction.Passes.Delay.WestSpelling.modeSpell]
  simp only [stem,String.append_right_inj,String.append_left_inj] at hpre
  obtain ⟨hp,hn⟩ := string_fixed_prefix_inj _ _ _ _
    (by cases p <;> cases q <;> rfl) hpre
  have hp' : p = q := by
    cases p <;> cases q <;> simp_all [Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  exact ⟨hm',hp',(String.append_right_inj ",").mp hn⟩

/-- Spelling identifies the reset-start constructor and its outer parameters,
while retaining token equality only at the spelling level. -/
theorem resetStart_preimage (g : Label) (μ : Mode) (p : Parity) (k : ResetToken)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = resetStartSpell μ p k) :
    ∃ token, g = .resetStart μ p token ∧ resetTokenSpell token = resetTokenSpell k := by
  have hp := congrArg (fun x : String => x.toList.take 14) h
  cases g with
  | resetStart ν q token =>
      obtain ⟨rfl,rfl,ht⟩ := resetStart_fields ν μ q p token k h
      exact ⟨token,rfl,ht⟩
  | north ν a =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
                      Tile.Construction.Passes.Delay.NorthSpelling.spell, portSpell, northBase,
                      resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | guide ν q t a =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, guidePortSpell,
                      resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | excursion ν q l a =>
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell, resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | west w =>
      rcases w with ⟨ν,q,l,a⟩
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
                      Tile.Construction.Passes.Delay.WestSpelling.spell,
                      Tile.Construction.Passes.Delay.WestSpelling.portSpell, resetStartSpell]
                      at hp <;>
        simp [String.toList_append] at hp
  | route ν q l a =>
      cases a <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
                      Tile.Construction.Passes.Delay.Spelling.routeSpell,
                      Tile.Construction.Passes.Delay.Spelling.routePortSpell, resetStartSpell]
                      at hp <;>
        simp [String.toList_append] at hp
  | gate ν =>
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.Spelling.gateSpell, resetStartSpell] at hp <;>
        simp [String.toList_append] at hp

end Tile.Construction.Passes.Delay.ResetSpelling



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

-- source: Tile.Construction.Passes.Delay.FrameExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FrameExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.WestSpelling

theorem guidePortSpell_mode_suffix
    (μ : Mode) (p : Parity) (s : DState) (g : GuidePort) :
    ∃ stem : String,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell μ p s g =
        stem ++ modeSpell μ := by
  cases g with
  | entrance =>
      refine ⟨"c43-r1-guide-in[" ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.StateView.stateName s ++ "]~", ?_⟩
      rfl
  | edge i =>
      refine ⟨"c43-r1-edge[guide," ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.StateView.stateName s ++ "," ++
        toString i.val ++ "]~", ?_⟩
      rfl
  | fork =>
      refine ⟨"c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.StateView.stateName s ++ "]~", ?_⟩
      rfl

theorem query_spell_mode_suffix
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    ∃ (stem : String) (μ : Mode), spell g = stem ++ modeSpell μ := by
  cases hq with
  | north μ port =>
      refine ⟨Tile.Construction.Passes.Delay.NorthSpelling.portSpell port ++ "~",
        μ, ?_⟩
      simp [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.spell,
        String.append_assoc]
  | guide μ p s port =>
      obtain ⟨stem, hs⟩ := guidePortSpell_mode_suffix μ p s port
      exact ⟨stem, μ, hs⟩
  | resetStart μ p token =>
      refine ⟨"c43-r1-reset-start[" ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token ++
        "]~", μ, ?_⟩
      rfl
  | west g =>
      rcases g with ⟨μ, p, k, port⟩
      refine ⟨Tile.Construction.Passes.Delay.WestSpelling.portSpell p port ++
        "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~",
        μ, ?_⟩
      simp [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,
        String.append_assoc]
  | route μ p k port =>
      refine ⟨routePortSpell p port ++ "#" ++
        Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~",
        μ, ?_⟩
      simp [Tile.Construction.Passes.Delay.Spelling.spell, routeSpell, String.append_assoc]

end Tile.Construction.Passes.Delay.FrameExclusion



end

-- source: Tile.Construction.Passes.Delay.ExitReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ExitReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute

open Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.StructuralRouteEntry

theorem exitWireLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isExitWire l = false) (hg : isExitWire g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem exitWireLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isExitWire l = false)
    (hg : isExitWire g = true) : False :=
  exitWireLabel_ne l g hl hg (Option.some.inj he)

theorem noExitWire_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isExitWire g₁ = false) (h₂ : isExitWire g₂ = false) :
    NoExitWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noExitWire_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoExitWire (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoExitWire x.2 := by
  cases p
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_bridgeStartTile,
      noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .even s b i
    · exact noExitWire_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_startSecondTile,
      noExitWire_bridgeStartTile, noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .odd s b i
    · exact noExitWire_oddTerminal μ .odd s b (a, t) h

theorem noExitWire_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoExitWire t) :
    NoExitWire (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noExitWire_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExitWire t := noExitWire_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noExitWire_tile2 <;> simp [isExitWire]
    · simpa only [hbridge] using noExitWire_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExitWire_changedStoreTile μ p s b q t ht

theorem noExitWire_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction

theorem noExitWire_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact noExitWire_returnTile μ p s b i e g hg he

theorem noExitWire_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExitWire_changedReturnTile μ p s b i
    · apply noExitWire_tile2 <;> simp [isExitWire]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExitWire_changedReturnTile μ p s b i

end Tile.Construction.Passes.Delay.ExitReceivers



end

-- source: Tile.Construction.Passes.Delay.ResetSupport
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralResetLabels

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

open Tile.Construction.Passes.Delay.ResetSpelling Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.ExitReceivers

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

theorem lo_tail_no_reset (μ ν : Mode) (p q : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ (if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b))
    (d : Direction 3) (token : ResetToken) : x.2 d ≠ some (.resetStart ν q token) := by
  split_ifs at hx
  · simp only [oddLoTail,List.mem_singleton] at hx
    subst x
    simp only [Tile.Construction.Passes.Delay.Store.tile2]
    split_ifs <;> simp
  · simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with
        rfl | rfl | rfl <;> simp only
                                [Tile.Construction.Passes.Delay.Store.tile2] <;> split_ifs <;> simp

/-- Every station reset-start face comes from its fork's successor state. -/
theorem station_reset_support (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (d : Direction 3) (ν : Mode) (q : Parity) (token : ResetToken)
    (hf : t d = some (.resetStart ν q token)) : ∃ s : DState, token = resetToken s := by
  obtain ⟨μ,p,s,b,z,hz⟩ := (mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,nativeStationPiece,List.mem_append,List.mem_singleton] at hz
  rcases hz with (((hr | hs) | ht) | hg) | hfork
  · obtain ⟨r,_,heq⟩ := List.mem_map.mp hr
    have he := (congrFun (congrArg Prod.snd heq) d).trans hf
    cases r <;> simp only [readerTile] at he <;> split_ifs at he <;> simp_all
  · exact False.elim (noExitWire_nativeStorePiece μ p s b (z,t) hs d
      (.resetStart ν q token) rfl hf)
  · simp only [nativeReturnPiece,List.mem_append] at ht
    rcases ht with hpath | htail
    · exact False.elim (noExitWire_nativeReturnPath μ p s b (z,t) hpath d
        (.resetStart ν q token) rfl hf)
    · obtain ⟨⟨z',u⟩,hu,heq⟩ := List.mem_map.mp htail
      have he := (congrFun (congrArg Prod.snd heq) d).trans hf
      simp only [changedLoTile] at he
      split_ifs at he <;> try simp at he
      exact False.elim (lo_tail_no_reset μ ν p q s b (z',u) hu d token he)
  · obtain ⟨i,_,heq⟩ := List.mem_map.mp hg
    have he := (congrFun (congrArg Prod.snd heq) d).trans hf
    simp only [guideTile] at he
    split_ifs at he <;> simp_all
  · have he := (congrFun (congrArg Prod.snd hfork) d).symm.trans hf
    simp only [forkTile] at he
    split_ifs at he <;> simp_all
    exact ⟨(delta s b).2.val,(delta s b).2.property,he.2.2.symm⟩

theorem serial_property (P : Label → Prop)
    (xs : List Tile.Construction.Passes.Delay.StructuralRoutePrefix.Pt)
        (producer : Tile.Construction.Passes.Delay.StructuralRoutePrefix.Pt)
    (incoming : Label) (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (hi : P incoming) (he : ∀ n, P (edge n))
    (hf : ∀ d g, finalPort = some (d,g) → P g)
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hg : serialTile xs producer incoming edge finalPort i e = some g) : P g := by
  by_contra hn
  exact serialTile_ne_label xs producer incoming edge finalPort i g
    (fun h => hn (h ▸ hi)) (fun n h => hn (h ▸ he n))
    (fun d l h hl => hn (hl ▸ hf d l h)) e hg

/-- A reset-start face in any route role uses its incoming live key token. -/
theorem role_reset_support (μ : Mode) (p : Parity) (k : DKey) (r : Role k)
    (d : Direction 3) (ν : Mode) (q : Parity) (token : ResetToken)
    (hf : roleTile μ p k r d = some (.resetStart ν q token)) : token = .live k := by
  change ResetAllowed k (.resetStart ν q token)
  cases r with
  | «prefix» i =>
      simp only [roleTile,prefixTile] at hf
      apply serial_property (ResetAllowed k) _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · rfl
      · intro n; cases k <;> trivial
      · intro d g h
        cases k with
        | idle phase => simp [prefixFinal] at h; rcases h with ⟨rfl,rfl⟩; trivial
        | deposit phase bit first final =>
            cases final <;> simp [prefixFinal] at h <;> rcases h with ⟨rfl,rfl⟩ <;> trivial
        | dormant => simp [prefixFinal] at h
  | tailFork hc =>
      simp only [roleTile,tailForkTile] at hf
      split_ifs at hf <;> simp_all
  | lowerFirst hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property (ResetAllowed k) _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n; trivial
      · intro e g h; cases h; trivial
  | lowerMiddle hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property (ResetAllowed k) _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n; trivial
      · intro e g h; cases h; trivial
  | west hc i =>
      simp only [roleTile,Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at hf
      cases h : Tile.Construction.Passes.Delay.West.westTile μ p k i d <;> simp [h] at hf
  | middleFork hc =>
      simp only [roleTile,middleForkTile] at hf
      split_ifs at hf <;> simp_all
  | head hc i =>
      simp only [roleTile,headTile] at hf
      apply serial_property (ResetAllowed k) _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n; trivial
      · intro e g h; cases h
        cases k <;> simp [nextLaunch,ResetAllowed]

/-- The complete operational typed stock has only actual valid-state reset tokens. -/
theorem source_reset_support (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock) (d : Direction 3)
    (μ : Mode) (p : Parity) (token : ResetToken) (hf : t d = some (.resetStart μ p token)) :
    ∃ s : DState, token = resetToken s := by
  rcases (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff t).mp ht with hs | hr
  · exact station_reset_support t hs d μ p token hf
  · obtain ⟨⟨⟨ν,q,s⟩,r⟩,heq⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile ν q (keyOf s.val) r = t at heq
    rw [← heq] at hf
    have hk := role_reset_support ν q (keyOf s.val) r d μ p token hf
    refine ⟨s.val,?_⟩
    rw [hk]
    have hl := s.property
    cases he : keyOf s.val <;> simp_all [resetToken,DKey.live]

end Tile.Construction.Passes.Delay.StructuralResetLabels



end

-- source: Tile.Construction.Passes.Delay.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellInj

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Delay.SpellFacts (StockLabel SpellFacts)

theorem stock_implemented {g : Label} (h : StockLabel g) :
    Tile.Construction.Passes.Delay.FaceSupport.Implemented g := by
  obtain ⟨t, ht, d, hd⟩ := h
  exact Tile.Construction.Passes.Delay.FaceSupport.source_implemented t ht d g hd

/-- **The source spelling is injective on stock labels.** -/
theorem spell_inj_stock {a b : Label} (ha : StockLabel a) (hb : StockLabel b)
    (h : Tile.Construction.Passes.Delay.Spelling.spell a =
        Tile.Construction.Passes.Delay.Spelling.spell b) : a = b := by
  cases b with
  | north μ x => exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage a μ
                  x h
  | guide μ p s x => exact Tile.Construction.Passes.Delay.GuideSpelling.guide_preimage a μ p s x h
  | resetStart μ p tok =>
    obtain ⟨tok', rfl, hts⟩ := Tile.Construction.Passes.Delay.ResetSpelling.resetStart_preimage a μ
        p tok h
    obtain ⟨t1, ht1, d1, hd1⟩ := ha
    obtain ⟨t2, ht2, d2, hd2⟩ := hb
    obtain ⟨s1, rfl⟩ := Tile.Construction.Passes.Delay.StructuralResetLabels.source_reset_support t1
        ht1 d1 μ p tok' hd1
    obtain ⟨s2, rfl⟩ := Tile.Construction.Passes.Delay.StructuralResetLabels.source_reset_support t2
        ht2 d2 μ p tok hd2
    rw [Tile.Construction.Passes.Delay.ResetSpelling.reset_state_spelling_injective hts]
  | west w => exact Tile.Construction.Passes.Delay.WestSpelling.west_preimage a w h
  | route μ p k x => exact Tile.Construction.Passes.Delay.RouteSpelling.route_preimage a μ p k x h
  | gate μ p =>
    cases a with
    | gate ν q =>
      have h' : Tile.Construction.Passes.Delay.Spelling.gateSpell ν q =
          Tile.Construction.Passes.Delay.Spelling.gateSpell μ p := h
      cases ν <;> cases q <;> cases μ <;> cases p <;>
        first
        | rfl
        | (exfalso; revert h'; decide)
    | north ν x =>
      exact absurd (Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ ν x
          h.symm) (by simp)
    | guide ν q t x =>
      exact absurd (Tile.Construction.Passes.Delay.GuideSpelling.guide_preimage _ ν q t x h.symm)
          (by simp)
    | resetStart ν q k =>
      obtain ⟨tok, he, -⟩ := Tile.Construction.Passes.Delay.ResetSpelling.resetStart_preimage _ ν q
          k h.symm
      cases he
    | west w =>
      exact absurd (Tile.Construction.Passes.Delay.WestSpelling.west_preimage _ w h.symm) (by simp)
    | route ν q k x =>
      exact absurd (Tile.Construction.Passes.Delay.RouteSpelling.route_preimage _ ν q k x h.symm)
          (by simp)
    | excursion ν q k x =>
      exact absurd (stock_implemented ha)
          (by simp [Tile.Construction.Passes.Delay.FaceSupport.Implemented])
  | excursion μ p k x =>
    exact absurd (stock_implemented hb)
        (by simp [Tile.Construction.Passes.Delay.FaceSupport.Implemented])

/-- **The spelling facts of the DELAY stock.** -/
theorem spellFacts_holds : SpellFacts where
  noExcursion μ p k x h := by
    have := stock_implemented h
    simp [Tile.Construction.Passes.Delay.FaceSupport.Implemented] at this
  inj _ _ ha hb h := spell_inj_stock ha hb h
  north_pre g μ a h := Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage g μ
      a h

end Tile.Construction.Passes.Delay.SpellInj



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



end

-- source: Tile.Construction.Native.RotatedRef
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.RotatedRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- Positive bond under all-positive strengths: equal, non-blank faces. -/
theorem pos_bond_iff {L : Type} [DecidableEq L] (G : GluePhysics L)
    (hG : ∀ l, 0 < G.strength l) (a b : GluePort L) :
    0 < G.bond a b ↔ a = b ∧ b.isSome := by
  rw [GluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨l, rfl, rfl, -⟩
    simp
  · rintro ⟨rfl, h⟩
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.mp h
    exact ⟨l, rfl, rfl, hG l⟩

/-- **Face maps carry the face relation** (`σ` commuting with `opposite`, `g` faithful). -/
theorem faceRel_faceMap (S : System 3 La) (σ : Equiv.Perm (Direction 3))
    (hopp : ∀ e, σ e.opposite = (σ e).opposite) (g : La → Lb) (Dom : PhysicalTile 3 La → Prop)
    (hg : SpellFaithful S g Dom) : FaceRel S (faceMap σ g) σ Dom := by
  intro u hu e t ht
  have h1 : σ.symm (σ e).opposite = e.opposite := by
    rw [← hopp, Equiv.symm_apply_apply]
  simp only [faceMap, h1, Equiv.symm_apply_apply, Option.isSome_map]
  constructor
  · rintro ⟨heq, hs⟩
    exact ⟨hg u hu e t ht heq, hs⟩
  · rintro ⟨heq, hs⟩
    exact ⟨by rw [heq], hs⟩

end Generic

section Native

open Tile.Construction.Native.KeyParams (frameTile)

open Tile.Construction.Native.QT (rhoPow)

theorem dirR_opposite (r : ℕ) (e : Direction 3) : dirR r e.opposite = (dirR r e).opposite :=
  QuarterTurn.rotateDirection_opposite _ e

end Native

end

end Tile.Construction.Native.RotatedRef



end

-- source: Tile.Construction.Passes.Delay.NativeLaw
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.NativeLaw

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control (Mode Parity DState)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Native.RotatedRef (faceMap dirR dirR_opposite SpellFaithful faceRel_faceMap FaceRel)

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.Stage.J (refDly refDly_tileSet refDly_pos)

theorem dlyN_faceMap (s : Fin 4) : dlyN s = faceMap (dirR s.val) (gS s) := by
  funext t d
  simp only [dlyN, faceMap, gS, GlueLift.liftTile_apply,
      Tile.Construction.Family.FrameAction.rotateTile_apply,
    Tile.Construction.Family.FrameAction.standard_rotDir_symm_apply,
        Tile.Construction.Family.FrameAction.standard_rotLabel, Option.map_map]
  have hs : s.val % 4 = s.val := Nat.mod_eq_of_lt s.isLt
  simp only [dirR, hs]
  rfl

open Tile.Construction.Passes.Delay.SpellFacts (StockLabel SpellFacts)

theorem lastC_append (x y : String) (hy : y ≠ "") : lastC (x ++ y) = lastC y := by
  have hy' : y.toList ≠ [] := by
    intro h; apply hy; exact String.toList_eq_nil_iff.mp h
  simp only [lastC, String.toList_append]
  rw [List.getLast?_append_of_ne_nil _ hy']

/-- Non-gate stock spellings end in the mode letter. -/
theorem lastC_spell (hS : SpellFacts) {g : Label} (hg : StockLabel g)
    (hng : ∀ μ p, g ≠ .gate μ p) :
    lastC (Tile.Construction.Passes.Delay.Spelling.spell g) = some 'D' ∨
      lastC (Tile.Construction.Passes.Delay.Spelling.spell g) = some 'T' := by
  have hq : Tile.Construction.Passes.Delay.FrameExclusion.InternalReceiverQuery zm g := by
    cases g with
    | north μ a => exact .north zm μ a
    | guide μ p s a => exact .guide zm μ p s a
    | resetStart μ p k => exact .resetStart zm μ p k
    | west w => exact .west zm w
    | route μ p k a => exact .route zm μ p k a
    | gate μ p => exact absurd rfl (hng μ p)
    | excursion μ p k a => exact absurd hg (hS.noExcursion μ p k a)
  obtain ⟨stem, μ, hs⟩ := Tile.Construction.Passes.Delay.FrameExclusion.query_spell_mode_suffix hq
  rw [hs]
  cases μ
  · left; rw [lastC_append _ _ (by decide)]; decide
  · right; rw [lastC_append _ _ (by decide)]; decide

theorem lastC_gateBase (μ : Mode) (p : Parity) :
    lastC (Tile.Construction.Family.F0DelayTagged.gateBase μ p) = some ']' := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  rw [lastC_append _ _ (by decide)]
  decide

theorem render_ne_zero (x : String) (k : Fin 4) (hk : k.val ≠ 0) :
    Tile.Construction.Family.F0TaggedCore.render (x, k) = x ++ ("@F" ++ toString k.val) := by
  simp [Tile.Construction.Family.F0TaggedCore.render, hk, String.append_assoc]

theorem lastC_tag (x : String) (k : Fin 4) (hk : k.val ≠ 0) :
    lastC (Tile.Construction.Family.F0TaggedCore.render (x, k)) =
      (if k.val = 1 then some '1' else if k.val = 2 then some '2' else some '3') := by
  rw [render_ne_zero x k hk, lastC_append _ _ (by fin_cases k <;> simp_all <;> decide)]
  fin_cases k <;> simp_all <;> decide

theorem render_zero (x : String) : Tile.Construction.Family.F0TaggedCore.render (x, 0) = x := by
  simp [Tile.Construction.Family.F0TaggedCore.render]

/-- **The frame rendering is injective on digit-free stems.** -/
theorem render_inj (x y : String) (k j : Fin 4) (hx : NoDigit x) (hy : NoDigit y)
    (h : Tile.Construction.Family.F0TaggedCore.render (x, k) =
        Tile.Construction.Family.F0TaggedCore.render (y, j)) :
    x = y ∧ k = j := by
  by_cases hk : k.val = 0 <;> by_cases hj : j.val = 0
  · have hk' : k = 0 := Fin.ext hk
    have hj' : j = 0 := Fin.ext hj
    subst hk' hj'
    simpa [Tile.Construction.Family.F0TaggedCore.render] using h
  · exfalso
    have hl := congrArg lastC h
    have hk' : k = 0 := Fin.ext hk
    subst hk'
    rw [render_zero, lastC_tag y j hj] at hl
    obtain ⟨h1, h2, h3⟩ := hx
    split_ifs at hl <;> simp_all
  · exfalso
    have hl := congrArg lastC h
    have hj' : j = 0 := Fin.ext hj
    subst hj'
    rw [render_zero, lastC_tag x k hk] at hl
    obtain ⟨h1, h2, h3⟩ := hy
    split_ifs at hl <;> simp_all
  · have hl := congrArg lastC h
    rw [lastC_tag x k hk, lastC_tag y j hj] at hl
    have hkj : k = j := by
      apply Fin.ext
      have hk4 := k.isLt
      have hj4 := j.isLt
      split_ifs at hl <;> simp_all <;> omega
    subst hkj
    rw [render_ne_zero x k hk, render_ne_zero y k hk] at h
    exact ⟨(String.append_left_inj _).mp h, rfl⟩

theorem noDigit_tagged (hS : SpellFacts) {g : Label} (hg : StockLabel g) :
    NoDigit (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
  by_cases hgate : ∃ μ p, g = .gate μ p
  · obtain ⟨μ, p, rfl⟩ := hgate
    simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell_gate,
        Tile.Construction.Family.F0DelayTagged.gateTagged]
    rw [NoDigit, lastC_gateBase]
    decide
  · have hng : ∀ μ p, g ≠ .gate μ p := fun μ p h => hgate ⟨μ, p, h⟩
    have hts : (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 =
        Tile.Construction.Passes.Delay.Spelling.spell g := by
      cases g with
      | gate μ p => exact absurd rfl (hng μ p)
      | _ => rfl
    rw [hts, NoDigit]
    rcases lastC_spell hS hg hng with h | h <;> rw [h] <;> decide

/-- **The frame spelling is injective on stock labels** (every side). -/
theorem gS_inj_stock (hS : SpellFacts) (s : Fin 4) {a b : Label} (ha : StockLabel a)
    (hb : StockLabel b)
    (h : gS s a = gS s b) : a = b := by
  obtain ⟨h1, h2⟩ := render_inj _ _ _ _ (noDigit_tagged hS ha) (noDigit_tagged hS hb) h
  have htag : Tile.Construction.Family.F0DelayTagged.taggedSpell a =
      Tile.Construction.Family.F0DelayTagged.taggedSpell b := by
    have h2' : (Tile.Construction.Family.F0DelayTagged.taggedSpell a).2 =
        (Tile.Construction.Family.F0DelayTagged.taggedSpell b).2 := by
      have := congrArg (fun k : Fin 4 => k - s) h2
      simpa using this
    exact Prod.ext h1 h2'
  by_cases hga : ∃ μ p, a = .gate μ p
  · obtain ⟨μ, p, rfl⟩ := hga
    cases b with
    | gate ν q =>
      have := Tile.Construction.Family.F0DelayTagged.gateTagged_injective (a₁ := (μ, p))
          (a₂ := (ν, q)) htag
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    | _ => simp [Tile.Construction.Family.F0DelayTagged.taggedSpell,
            Tile.Construction.Family.F0DelayTagged.gateTagged] at htag
  · cases b with
    | gate ν q =>
      cases a with
      | gate μ p => exact absurd ⟨μ, p, rfl⟩ hga
      | _ => simp [Tile.Construction.Family.F0DelayTagged.taggedSpell,
              Tile.Construction.Family.F0DelayTagged.gateTagged] at htag
    | _ =>
      cases a with
      | gate μ p => exact absurd ⟨μ, p, rfl⟩ hga
      | _ =>
        exact hS.inj _ _ ha hb (by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell] using
                                    htag)

/-- **The frame spelling is faithful across faces of the stock** (every side),
using the proved spelling facts of the actual source stock. -/
theorem spellFaithful_gS (s : Fin 4) : SpellFaithful refDly (gS s) Dom := by
  intro u hu e t ht h
  cases hue : u e with
  | none =>
    rw [hue] at h
    cases hte : t e.opposite with
    | none => rfl
    | some a => rw [hte] at h; cases h
  | some b =>
    rw [hue] at h
    cases hte : t e.opposite with
    | none => rw [hte] at h; cases h
    | some a =>
      rw [hte] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact congrArg some (gS_inj_stock Tile.Construction.Passes.Delay.SpellInj.spellFacts_holds s
          ⟨t, ht, _, hte⟩ ⟨u, hu, _, hue⟩ h)

/-- **`FaceRel` at the native DELAY map** (every side). -/
theorem faceRel_dlyN (s : Fin 4) : FaceRel refDly (dlyN s) (dirR s.val) Dom := by
  rw [dlyN_faceMap]
  exact faceRel_faceMap refDly (dirR s.val) (dirR_opposite s.val) (gS s) Dom (spellFaithful_gS s)

end Tile.Construction.Passes.Delay.NativeLaw



end

-- source: Tile.Construction.Orientation.Delay
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Delay

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.Stage.J (refDly refDly_tileSet refDly_pos)

open Tile.Construction.Passes.Delay.DepositFBoundary (dlyRenderedTile)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

end StationSupport

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Station

theorem native_faceRel (j : Fin 4) :
    Tile.Construction.Native.RotatedRef.FaceRel refDly (dlyRenderedTile j)
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j)
          Tile.Construction.Passes.Delay.NativeLaw.Dom := by
  have hm : Tile.Construction.Passes.Delay.NativeLaw.dlyN j = dlyRenderedTile j := rfl
  have hd : Tile.Construction.Native.RotatedRef.dirR j.val =
      (Tile.Construction.Family.FrameAction.standard String).rotDir j := by
    unfold Tile.Construction.Native.RotatedRef.dirR
    rw [Nat.mod_eq_of_lt j.isLt]
    rfl
  simpa only [hm, hd] using Tile.Construction.Passes.Delay.NativeLaw.faceRel_dlyN j

theorem native_incoming_proof (parent child : PhysicalTile 3 Label)
    (j : Fin 4) (d : Direction 3)
    (parent_owned : parent ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (child_owned : child ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (matching : dlyRenderedTile j child
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j d).opposite) =
      dlyRenderedTile j parent ((Tile.Construction.Family.FrameAction.standard String).rotDir j d))
    (present : (dlyRenderedTile j parent
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j d)).isSome = true) :
    child ∈ incomingTiles refDly parent d := by
  have hd : Tile.Construction.Passes.Delay.NativeLaw.Dom parent := by
    simpa only [Tile.Construction.Passes.Delay.NativeLaw.Dom, refDly_tileSet] using parent_owned
  have hc : child ∈ refDly.tileSet := by
    simpa only [refDly_tileSet] using child_owned
  have nativeMatch : child d.opposite = parent d ∧ (parent d).isSome :=
    (native_faceRel j parent hd d child hc).mp ⟨matching,present⟩
  apply mem_incomingTiles.mpr
  refine ⟨hc, ?_⟩
  exact (Tile.Construction.Native.RotatedRef.pos_bond_iff refDly.glue refDly_pos _ _).mpr
      nativeMatch

end StationSupport

namespace DecisionFork

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

end DecisionFork

namespace Travel

open Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.Construction.Travel.TrvStationOrient (strTile)

open Tile.Construction.Passes.Lift.Lift1J (Ent readerTileL)

open Tile.Construction.Travel.J (entsT)

open Tile.Construction.Travel.TrvControl (written)

end Travel

end

end Tile.Construction.Orientation.Delay



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Delay in
open Tile.Construction.Orientation.Delay.StationSupport in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Delay.StructuralRoutePrefix in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation in
open Tile.Construction.Passes.Delay.StructuralRouteRoles in
open Tile.Construction.Passes.Delay.PrefixReceivers in
open Tile.Construction.Passes.Delay.SegmentGeometry in
open Tile.Construction.Passes.Delay.HeadGeometry in
open Tile.Construction.Passes.Delay.Stage.J (refDly) in
open Tile.Construction.Passes.Delay.DepositFBoundary (dlyRenderedTile) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock) in
open Tile.Construction.Passes.Delay.Reader in
open Tile.Construction.Passes.Delay.Store in
open Tile.Construction.Passes.Delay.Return in
open Tile.Construction.Passes.Delay.Station in
open Tile.Construction.Passes.Delay.Guide in
open Tile.Construction.Passes.Delay.PassRouteRun in
open Tile.Construction.Passes.Delay.StoreRun in
open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover) in
open Tile.Construction.Passes.Delay.Reader in
open Tile.Construction.Passes.Delay.Station in
theorem solution :
    ∀ (parent child : PhysicalTile 3 Label)
    (j : Fin 4) (d : Direction 3)
    (parent_owned : parent ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (child_owned : child ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (matching : dlyRenderedTile j child
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j d).opposite) =
      dlyRenderedTile j parent ((Tile.Construction.Family.FrameAction.standard String).rotDir j d))
    (present : (dlyRenderedTile j parent
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j d)).isSome = true),
    child ∈ incomingTiles refDly parent d :=
  @Tile.Construction.Orientation.Delay.StationSupport.native_incoming_proof
end
