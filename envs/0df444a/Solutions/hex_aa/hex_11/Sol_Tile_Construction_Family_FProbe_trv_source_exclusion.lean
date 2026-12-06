-- Prove2me | solution 1 for Tile.Construction.Family.FProbe.trv_source_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:34:29.404465+00:00
-- url     : https://prove2.me/submissions/5422f4bc-207c-45a9-9ffa-1d6570c91b66

import Definitions.hex_27.hex_b4.Def_Tile_Construction_Family_FProbeTdm_grp
import Definitions.hex_e8.hex_74.Def_Tile_Construction_Family_FProbeHeadsL

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Travel.TrvStation



end

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Travel.TrvFamily



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

theorem penult_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) : penult (label j ℓ) = some 'F' := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.Family.ProbeTailFSourceLeaves
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceLeaves

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- A suffix whose penultimate character is not F and whose last character
is not a closing bracket gives the mixed branch for any preceding string. -/
theorem suffix_sourceOK (H : List String) (a b : String)
    (hlen : 2 ≤ b.toList.length) (hp : penult b ≠ some 'F')
    (hl : lastChar b ≠ some ']') : SourceOK H (a ++ b) := by
  right
  constructor
  · intro j hj l he
    have hh := congrArg penult he
    rw [penult_append a hlen, penult_label hj] at hh
    exact hp hh
  · intro hc
    change lastChar (a ++ b) = some ']' at hc
    have hne : b.toList ≠ [] := by
      intro he
      rw [he] at hlen
      simp at hlen
    rw [lastChar_append a hne] at hc
    exact hl hc

/-- Mode-ending source labels are unframed and nonclosed, independently of
all text before the mode character. -/
theorem mode_sourceOK (H : List String) (s : String)
    (hm : lastChar s = some 'D' ∨ lastChar s = some 'T') : SourceOK H s := by
  right
  constructor
  · intro j hj l he
    have hh := congrArg lastChar he
    rw [lastChar_label hj] at hh
    rcases hm with hm | hm <;> rw [hm] at hh <;>
      fin_cases j <;> simp [digit] at hh hj
  · intro hc
    change lastChar s = some ']' at hc
    rcases hm with hm | hm <;> rw [hm] at hc <;> cases hc

end Tile.Construction.Family.ProbeTailFSourceLeaves



end

-- source: Tile.Construction.Family.FProbeStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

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

theorem Stem.ok {ℓ : String} (h : Stem ℓ) : OK ℓ := Or.inl h

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeHeadsL
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

theorem H_toList : H.map String.toList = HL := by decide +kernel

/-- Separation of a stem from the heads, read on character lists. -/
theorem sep_of_list {p : String} {a : List Char} (hp : p.toList = a) (hs : SepL a HL) :
    Sep p H := by
  intro h hh
  have hm : h.toList ∈ HL := by
    rw [← H_toList]
    exact List.mem_map_of_mem hh
  rw [hp]
  exact hs _ hm

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeDly
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

namespace FDly

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

/-- A spelling ending in the DELAY mode letter is `OK`. -/
theorem mode_ok (x : String) (μ : Mode) :
    OK (x ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  apply Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK H
  cases μ
  · exact Or.inl (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

end FDly

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- A TDM mode-suffixed spelling is `OK`. -/
theorem mode_ok (μ : Mode) (a : String) : OK (modeSpell μ a) := by
  apply Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK H
  cases μ
  · exact Or.inl (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

theorem lo_ok (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    OK (Tile.Construction.Passes.Tdm.North.lo j μ p k) := mode_ok _ _

end TdmHard

end FTdm

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem TileStem.ok {t : PhysicalTile 3 String} (h : TileStem t) : TileOK t :=
  fun e l hl => (h e l hl).ok

theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem allOK_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllOK a) (hb : AllOK b) : AllOK (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allOK_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileOK x.2) (hl : AllOK l) : AllOK (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allOK_nil : AllOK [] := by intro x hx; simp at hx

theorem allOK_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileOK (f a).2) : AllOK (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allOK_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllOK (f a)) : AllOK (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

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

/-- Every north17 station port of TRAVEL: parity, then the state-name root `TRV`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := trv_ssn s
    cases p <;>
      (dsimp only [northPortSpell, northBase, Tile.Construction.Travel.TrvSpelling.sourceStateName,
          paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               repeat (first
                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FProbe.Pre.intro
                                                                (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _))))
                                   | with_reducible apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := trv_ssn c
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        Tile.Construction.Travel.TrvSpelling.sourceStateName, paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               repeat (first
                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FProbe.Pre.intro
                                                                (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _))))
                                   | with_reducible apply Stem.append)))))))

/-- Every TRAVEL guide port: parity, then the state-name root. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  obtain ⟨r, hr⟩ := trv_ssn next
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; ((
                                                                         (simp only [hr, ↓reduceIte, ← String.append_assoc,
                                                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                             repeat (first
                                                                                                 | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.OwnedCore in (
                                                                                                                          exact Tile.Construction.Family.FProbe.Pre.intro
                                                                                                                              (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                                                                                                              (List.prefix_refl _))))
                                                                                                 | with_reducible apply Stem.append)))))))

/-- Every TRAVEL route key name begins with `TRV`. -/
theorem trv_keyName_root (k : Tile.Construction.Travel.TrvKey.Key) :
    ∃ r, Tile.Construction.Travel.TrvKey.keyName k = "TRV" ++ r := by
  cases k with
  | contD => exact ⟨"cD", by decide⟩
  | contT => exact ⟨"cT", by decide⟩
  | nextD => exact ⟨"nD", by decide⟩
  | nextT => exact ⟨"nT", by decide⟩
  | delayD => exact ⟨"dlyD", by decide⟩
  | delayT => exact ⟨"dlyT", by decide⟩
  | tdmD => exact ⟨"tdmD", by decide⟩
  | tdmT => exact ⟨"tdmT", by decide⟩
  | tdn0 => exact ⟨"tdn0", by decide⟩
  | tdn1 => exact ⟨"tdn1", by decide⟩
  | tdn3 => exact ⟨"tdn3", by decide⟩

/-- The station reset start at either parity: the token is a `TRV…` key, `dormant-bad`, or
`dormant-TRV…`. -/
theorem trv_resetStartSpell_stem (p : Parity) (s : Tile.Construction.Travel.TrvControl.State) :
    Stem (resetStartSpell p s) := by
  obtain ⟨r, hr⟩ := trv_ssn s
  cases p <;>
    (dsimp only [resetStartSpell, paritySpell, resetTokenSpell]
     split
     · rename_i key _
       obtain ⟨t, ht⟩ := trv_keyName_root key
       ((
           (simp only [ht, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               repeat (first
                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FProbe.Pre.intro
                                                                (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _))))
                                   | with_reducible apply Stem.append))))))
     · simp only [← String.append_assoc, String.reduceAppend]; (open Tile.Construction.Family.FProbe.FTdn Tile.Construction.Passes.Tdn.Core in (
                                                                   repeat (first
                                                                       | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.OwnedCore in (
                                                                                      exact Tile.Construction.Family.FProbe.Pre.intro
                                                                                          (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                                                                          (List.prefix_refl _))))
                                                                       | with_reducible apply Stem.append)))
     · ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               repeat (first
                                   | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.OwnedCore in (
                                                            exact Tile.Construction.Family.FProbe.Pre.intro
                                                                (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                                                (List.prefix_refl _))))
                                   | with_reducible apply Stem.append)))))))

theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (resetStart p k) := by
  obtain ⟨t, ht⟩ := trv_keyName_root k
  cases p <;> (dsimp only [resetStart, paritySpell]; ((
                                                         (simp only [ht, ↓reduceIte, ← String.append_assoc,
                                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdn Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                             repeat (first
                                                                                 | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.OwnedCore in (
                                                                                                          exact Tile.Construction.Family.FProbe.Pre.intro
                                                                                                              (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                                                                                              (List.prefix_refl _))))
                                                                                 | with_reducible apply Stem.append)))))))

/-- The literal key suffix `#TRV…`: last character not `]`, second-to-last not `F`. -/
theorem keySuffix_facts (k : Tile.Construction.Travel.TrvKey.Key) :
    2 ≤ ("#" ++ Tile.Construction.Travel.TrvKey.keyName k).toList.length ∧
      Tile.Construction.Family.ProbeTailOwnStrings.penult
          ("#" ++ Tile.Construction.Travel.TrvKey.keyName k) ≠ some 'F' ∧
      Tile.Construction.Family.ProbeTailOwnStrings.lastChar
          ("#" ++ Tile.Construction.Travel.TrvKey.keyName k) ≠ some ']' := by
  cases k <;> decide

/-- **A keyed route label is `OK`** on the unframed nonclosed branch of its key suffix,
whatever its (possibly reset-head) prefix and fields. -/
theorem keyed_ok (k : Tile.Construction.Travel.TrvKey.Key) (base : String) : OK (keyed k base) := by
  obtain ⟨h1, h2, h3⟩ := keySuffix_facts k
  unfold keyed
  rw [String.append_assoc]
  exact Tile.Construction.Family.ProbeTailFSourceLeaves.suffix_sourceOK H base _ h1 h2 h3

theorem trv_routeLabel_ok (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) :
    OK (routeLabel k family fields) := by
  unfold routeLabel
  exact keyed_ok k _

theorem trv_tailEdge_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    OK (tailEdge p k i) := trv_routeLabel_ok _ _ _

theorem trv_tailFork_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (tailFork p k) := trv_routeLabel_ok _ _ _

theorem trv_lowerStart_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool) :
    OK (lowerStart p k b) := trv_routeLabel_ok _ _ _

theorem trv_lowerEdge_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    OK (lowerEdge p k b i) := trv_routeLabel_ok _ _ _

theorem trv_westIn_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (westIn p k) := trv_routeLabel_ok _ _ _

theorem trv_westEdge_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    OK (westEdge p k i) := trv_routeLabel_ok _ _ _

theorem trv_westArrive_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (westArrive p k) := trv_routeLabel_ok _ _ _

theorem trv_upperStart_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (upperStart p k) := trv_routeLabel_ok _ _ _

theorem trv_headEdge_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    OK (headEdge p k i) := trv_routeLabel_ok _ _ _

/-- A TDN launch `lo[<parity>,<parity>:kTDN.<pass>,3]`. -/
theorem trv_tdnLaunch_stem (q : Parity) (n : Nat) : Stem (tdnLaunch q n) := by
  cases q <;> (dsimp only [tdnLaunch, paritySpell]
               simp only [← String.append_assoc, String.reduceAppend]; (open Tile.Construction.Family.FProbe.FTdn Tile.Construction.Passes.Tdn.Core in (
                                                                           repeat (first
                                                                               | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.OwnedCore in (
                                                                                              exact Tile.Construction.Family.FProbe.Pre.intro
                                                                                                  (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                                                                                  (List.prefix_refl _))))
                                                                               | with_reducible apply Stem.append))))

/-- Every receiver launch: TRV and TDN launches are stems, DELAY and TDM launches end with
their mode letter. -/
theorem trv_nextLaunch_ok (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    OK (nextLaunch p k) := by
  cases k
  · exact (trv_northPort_stem (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3)).ok
  · exact (trv_northPort_stem (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3)).ok
  · exact (trv_northPort_stem (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3)).ok
  · exact (trv_northPort_stem (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3)).ok
  · exact FDly.mode_ok (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~") _
  · exact FDly.mode_ok (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~") _
  · exact FTdm.TdmHard.lo_ok _ _ _ _
  · exact FTdm.TdmHard.lo_ok _ _ _ _
  · exact (trv_tdnLaunch_stem _ _).ok
  · exact (trv_tdnLaunch_stem _ _).ok
  · exact (trv_tdnLaunch_stem _ _).ok

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : Stem g₁) (h₂ : Stem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : OK incoming) (hedge : ∀ n, OK (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → OK g) :
    TileOK (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : OK incoming) (hedge : ∀ n, OK (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → OK g) :
    AllOK (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allOK_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : OK a) (hb : OK b) :
    TileOK (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Fin 30) :
    TileOK (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_ok _ _
    · exact trv_westEdge_ok _ _ _
  · split
    · exact trv_westEdge_ok _ _ _
    · exact trv_westArrive_ok _ _

theorem trv_threeTile_stem (a b c : String) (ha : OK a) (hb : OK b) (hc : OK c) :
    TileOK (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only OK labels. -/
theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5) :
    AllOK (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allOK_append (allOK_append (allOK_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k).ok
      (trv_tailEdge_ok p k) (by intro d g h; cases h; exact trv_tailFork_ok p k)
  · exact allOK_cons (trv_threeTile_stem _ _ _ (trv_tailFork_ok p k)
      (trv_lowerStart_ok p k true) (trv_upperStart_ok p k)) allOK_nil
  · apply allOK_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allOK_append (allOK_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_ok p k _)
        (trv_lowerEdge_ok p k _) (by intro d g h; cases h; exact trv_westIn_ok p k)
    · unfold westPiece
      exact allOK_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allOK_cons (trv_threeTile_stem _ _ _ (trv_westArrive_ok p k)
        (trv_lowerStart_ok p k false) (trv_upperStart_ok p k)) allOK_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_ok p k)
      (trv_headEdge_ok p k) (by intro d g h; cases h; exact trv_nextLaunch_ok p k)

end TRVRoute

theorem trv_stationPiece_ok (p : Tile.Construction.Travel.TrvSpelling.Parity)
    (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) : AllOK (Tile.Construction.Travel.TrvStation.stationPiece p s b) :=
  fun x hx => (trv_stationPiece_stem p s b x hx).ok

end FTrv

/-- **TRAVEL source exclusion.** Every face label of the frame-zero TRAVEL family (stations and
the eleven keyed return routes) meets the combined PROBE/reset/CHAIN source grammar
`SourceOK heads`: a separated literal prefix, or (keyed route labels) an unframed nonclosed
key suffix. -/
theorem trv_source_exclusion_proof :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn
      (fun _ s => Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
          Tile.Construction.Family.ProbeTailFCombinedTransport.heads s) := by
  intro i e l h
  have ht : Tile.Construction.Travel.TrvFamily.trvFamily.gen i ∈
      Tile.Construction.Travel.TrvFamily.trvFamily.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  generalize Tile.Construction.Travel.TrvFamily.trvFamily.gen i = t at ht h
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ :=
      (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp hs
    exact FTrv.trv_stationPiece_ok p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact FTrv.trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

end Tile.Construction.Family.FProbe



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FProbe in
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
theorem solution :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn
      (fun _ s => Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
          Tile.Construction.Family.ProbeTailFCombinedTransport.heads s) :=
  @Tile.Construction.Family.FProbe.trv_source_exclusion_proof
end
