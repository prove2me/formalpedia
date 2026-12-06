-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.TakeExclusion.keyed_not_takePrime
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:50:52.068124+00:00
-- url     : https://prove2.me/submissions/acd13010-52f6-4945-94ca-fbedab8b2646

import Definitions.hex_82.hex_65.Def_Tile_Construction_Labels_SelExhaustion
import Definitions.hex_44.hex_9c.Def_Tile_Construction_Take_LastClosed
import Definitions.hex_8f.hex_8e.Def_Tile_Construction_Take_Prime

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Native.SelectClassifierInverse
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace

/-- Each non-launch keyed-return stem starts with `edge[` or `reset-`, so it
cannot continue as the `north[` header of a store label. -/
theorem keyed_stem_ne_north (parity : Bool)
    (port : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : port ≠ .launch) (X Y : List Char) :
    (Tile.Construction.Family.SelectKeyedRoute.stem parity port).toList ++ X ≠ 'n' :: Y := by
  cases port <;>
    simp only [Tile.Construction.Family.SelectKeyedRoute.stem, String.toList_append,
      String.reduceToList, toString, List.cons_append, List.append_assoc, ne_eq,
      List.cons.injEq, Char.reduceEq, false_and, not_false_eq_true, not_true_eq_false] at hp ⊢

/-- A non-launch keyed-return spelling is the side header, a source stem and
the key suffix. -/
theorem keyed_spell_of_ne_launch (d : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (port : Tile.Construction.Family.SelectKeyedRoute.Port) (hp : port ≠ .launch) :
    Tile.Construction.Family.SelectKeyedRoute.spell d odd key port =
      "c43-r1-BF" ++ toString d.val ++ ":" ++
        Tile.Construction.Family.SelectKeyedRoute.stem odd port ++ "#" ++
        Tile.Construction.Family.SelectKeyedRoute.keyName key := by
  cases port <;> first | exact absurd rfl hp | rfl

/-- The launch spelling differs from every store label: its namespace is
`FUP`, absent, or `BF` followed by `lo[` where the store has `store[`. -/
theorem launch_spell_ne_store (d : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell d odd key ≠
      Tile.Construction.Native.CommonSelectSourceDecoder.storeLabel d p bp s t := by
  intro h
  have hlist := congrArg String.toList h
  cases key <;>
    simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
      Tile.Construction.Native.CommonSelectSourceDecoder.storeLabel,
      Tile.Construction.Native.CommonSelectSourceDecoder.wrap_eq, Tile.Construction.Labels.SourceSpell.lab,
      String.toList_append,
      String.reduceToList, toString, List.cons_append, List.append_assoc, List.nil_append,
      List.cons.injEq, List.append_cancel_left_eq, Char.reduceEq, false_and, and_false] at hlist

/-- Every keyed-return spelling has a route or launch header, which is
incompatible with the store header before either variable state field. -/
theorem keyed_spell_ne_store (d : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (port : Tile.Construction.Family.SelectKeyedRoute.Port)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    Tile.Construction.Family.SelectKeyedRoute.spell d odd key port ≠
      Tile.Construction.Native.CommonSelectSourceDecoder.storeLabel d p bp s t := by
  by_cases hp : port = .launch
  · subst hp
    exact launch_spell_ne_store d odd key p bp s t
  intro h
  have hlist := congrArg String.toList h
  rw [keyed_spell_of_ne_launch d odd key port hp] at hlist
  simp only [Tile.Construction.Native.CommonSelectSourceDecoder.storeLabel,
    Tile.Construction.Native.CommonSelectSourceDecoder.wrap_eq, Tile.Construction.Labels.SourceSpell.lab,
    String.toList_append, String.reduceToList, List.append_assoc, List.cons_append,
    List.nil_append, List.cons.injEq, List.append_cancel_left_eq, true_and] at hlist
  exact keyed_stem_ne_north odd port hp _ _ hlist

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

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

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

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

-- source: Tile.Construction.Take.LastClosed
section

set_option autoImplicit false

namespace Tile.Construction.Take.LastClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind xp zp)

open Tile.Construction.Native.SelectClassifier (selectData commitKind commitTile renderSelect renderedCommit storeClass)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel SourceWrite StateName wrap_eq)

theorem storeLabel_head (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    ∃ R, storeLabel d p bp s t = storeHead d ++ R := by
  have hlit : ":north[north17[base,store[" = ":north[north17[base," ++ ("store" ++ "[") := by
    decide
  unfold storeLabel
  rw [wrap_eq]
  unfold Tile.Construction.Labels.SourceSpell.lab
  generalize String.intercalate "," _ = I
  exact ⟨I ++ "]" ++ "]]", by simp only [storeHead, hlit, String.append_assoc]⟩

/-- A framed store label of side `d` is `DigitBF d`. -/
theorem storeLabel_digit (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName)
    (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.DigitBF d (Tile.Construction.Frames.Frozen.label j
        (storeLabel d p bp s t)) := by
  obtain ⟨R, hR⟩ := storeLabel_head d p bp s t
  refine ⟨":north[north17[base,store[" ++ R ++ Tile.Construction.Frames.Frozen.suffix j, ?_⟩
  unfold Tile.Construction.Frames.Frozen.label
  rw [hR]
  simp only [storeHead, Tile.Construction.Labels.SelExhaustion.bfStem, String.append_assoc]

end Tile.Construction.Take.LastClosed



end

-- source: Tile.Construction.Passes.Cbp.TakePrime
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakePrime

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName wrap_eq)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Platform.StaticContracts

/-- The CBP frame rotation fixes the upward face. -/
theorem zp_fixed (d : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d).val)).symm zp = zp := by
  fin_cases d <;> rfl

end Tile.Construction.Passes.Cbp.TakePrime



end

-- source: Tile.Construction.Passes.Cbp.TakeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Platform.StaticContracts

/-- **No keyed-return tile carries a prime TAKE face.** -/
theorem keyed_not_takePrime_proof (side : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (t : TileType 3 (GluePort Tile.Construction.Family.SelectKeyedRoute.Port)) (i : Fin 4)
        (k : Nat) :
    ¬ Tile.Construction.Take.Prime.TakePrime i k (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd key) t)) := by
  rintro ⟨s, u, -, hz⟩
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Passes.Cbp.TakePrime.zp_fixed,
      GlueLift.liftTile_apply,
    Option.map_map] at hz
  obtain ⟨port, -, he⟩ := Option.map_eq_some_iff.mp hz
  simp only [Function.comp_apply] at he
  have hdig := Tile.Construction.Take.LastClosed.storeLabel_digit i .e true s u
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i)
  have hside : side = i := by
    rcases Tile.Construction.Labels.SelExhaustion.route_class side odd key port with h1 | h1
    · have h2 : Tile.Construction.Labels.SelExhaustion.DigitBF side
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
          (Tile.Construction.Family.SelectKeyedRoute.spell side odd key port)) := h1.append _
      rw [he] at h2
      exact Tile.Construction.Labels.SelExhaustion.DigitBF.inj h2 hdig
    · have h2 : Tile.Construction.Labels.SelExhaustion.BStem
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
          (Tile.Construction.Family.SelectKeyedRoute.spell side odd key port)) := h1.append _
      rw [he] at h2
      exact absurd hdig.BFNs h2.not_BFNs
  subst hside
  exact keyed_spell_ne_store side odd key port .e true s u
      (Tile.Construction.Frames.Frozen.label_injective _ he)

end Tile.Construction.Passes.Cbp.TakeExclusion



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.TakeExclusion in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile) in
open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName) in
open Tile.Construction.Platform.StaticContracts in
theorem solution :
    ∀ (side : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (t : TileType 3 (GluePort Tile.Construction.Family.SelectKeyedRoute.Port)) (i : Fin 4)
        (k : Nat),
    ¬ Tile.Construction.Take.Prime.TakePrime i k (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd key) t)) :=
  @Tile.Construction.Passes.Cbp.TakeExclusion.keyed_not_takePrime_proof
end
