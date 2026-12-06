-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:01:23.618546+00:00
-- url     : https://prove2.me/submissions/d437b329-f2e3-47a6-8044-cde072f9dfa7

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Theorems.hex_88.hex_e4.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_station_M

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Passes.Delay.SpellingFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellingFields

/-- Fixed-width prefix fields can be recovered without any delimiter. -/
theorem string_fixed_prefix_inj (a b c d : String)
    (hlen : a.toList.length = c.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

end Tile.Construction.Passes.Delay.SpellingFields



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.SpellChars (nameChars sourceName_eq)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem nameChars_cons (s : State) : ∃ r : List Char, nameChars s = 'P' :: r := by
  cases s <;> exact ⟨_, rfl⟩

theorem ofList_P (r : List Char) : String.ofList ('P' :: r) = "P" ++ String.ofList r := by
  have h1 : ("P" : String) = String.ofList ['P'] := by rfl
  rewrite [h1, ← String.ofList_append]
  rfl

/-- **Every PROBE state name begins with `P`.** -/
theorem probe_name_stem (s : State) : ∃ r : String, sourceName s = "P" ++ r := by
  obtain ⟨r, hr⟩ := nameChars_cons s
  exact ⟨String.ofList r, by rw [sourceName_eq, hr, ofList_P]⟩

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Tile.Construction.Prefix.State.State) :
    ∃ r, Tile.Construction.Prefix.State.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Tile.Construction.Prefix.State.sourceName
      s).toList := by
    cases s <;>
      simp only [Tile.Construction.Prefix.State.sourceName, ← String.append_assoc,
          String.reduceAppend] <;>
      repeat (first
        | (decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Tile.Construction.Prefix.State.sourceName s
        = String.ofList (Tile.Construction.Prefix.State.sourceName s).toList :=
            (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.DepositTravelQueries
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelQueries

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

theorem key_prefix (key : Tile.Construction.Travel.TrvKey.Key) :
    ∃ tail, Tile.Construction.Travel.TrvKey.keyName key = "TRV" ++ tail := by
  cases key with
  | contD => exact ⟨"cD",rfl⟩
  | contT => exact ⟨"cT",rfl⟩
  | nextD => exact ⟨"nD",rfl⟩
  | nextT => exact ⟨"nT",rfl⟩
  | delayD => exact ⟨"dlyD",rfl⟩
  | delayT => exact ⟨"dlyT",rfl⟩
  | tdmD => exact ⟨"tdmD",rfl⟩
  | tdmT => exact ⟨"tdmT",rfl⟩
  | tdn0 => exact ⟨"tdn0",rfl⟩
  | tdn1 => exact ⟨"tdn1",rfl⟩
  | tdn3 => exact ⟨"tdn3",rfl⟩

end Tile.Construction.Passes.Delay.DepositTravelQueries



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

theorem suffix_facts (j : Fin 4) (hj : j.val ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) ∧
    (Tile.Construction.Frames.Frozen.suffix j).toList.reverse[1]? = some 'F' ∧
    2 ≤ (Tile.Construction.Frames.Frozen.suffix j).toList.length := by
  fin_cases j
  · exact absurd rfl hj
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem lastChar_ne (j : Fin 4) (hj : j.val ≠ 0) :
    Tile.Construction.Travel.TrvStationOrient.lastChar j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem label_last_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.getLast?_append, (suffix_facts j hj).1]
  rfl

theorem label_second_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.reverse[1]? = some 'F' := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; have := (suffix_facts j hj).2.2; omega)]
  exact (suffix_facts j hj).2.1

theorem not_fs_label (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    ¬ FrameSafe (Tile.Construction.Frames.Frozen.label j a) := by
  rintro (h | h)
  · unfold EndsBr at h
    rw [label_last_ne0 j hj a] at h
    exact lastChar_ne j hj (Option.some.inj h)
  · exact h (label_second_ne0 j hj a)

theorem label_zero_eq (j : Fin 4) (hj : j.val = 0) (a : String) :
    Tile.Construction.Frames.Frozen.label j a = a := by
  have : j = 0 := Fin.ext hj
  subst this
  exact Tile.Construction.Frames.Frozen.label_zero a

/-- A framed label whose base is frame-safe determines its frame and its base. -/
theorem frame_eq {a c : String} {j j' : Fin 4} (ha : FrameSafe a) (hc : FrameSafe c)
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' c) :
        j = j' ∧ a = c := by
  have hjj : j = j' := by
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · exact Fin.ext (hj.trans hj'.symm)
    · rw [label_zero_eq j hj] at h
      exact absurd (h ▸ ha) (not_fs_label j' hj' c)
    · rw [label_zero_eq j' hj'] at h
      exact absurd (h ▸ hc) (not_fs_label j hj a)
    · have h1 := label_last_ne0 j hj a
      rw [h, label_last_ne0 j' hj' c] at h1
      have h2 := Option.some.inj h1
      revert h2 hj hj'
      fin_cases j <;> fin_cases j' <;> decide
  subst hjj
  exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Passes.Delay.FieldSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FieldGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell bitSpell keySpell)

open Tile.Construction.Passes.Delay.FrameExclusion

theorem firstChar_ne (c d : Char) (hcd : c ≠ d) (a b : String) :
    String.singleton c ++ a ≠ String.singleton d ++ b := by
  intro h
  have hp := (Tile.Construction.Passes.Delay.SpellingFields.string_fixed_prefix_inj
    (String.singleton c) a (String.singleton d) b
    (by simp only [String.toList_singleton, List.length_singleton]) h).1
  have hh : [c] = [d] := by
    simpa only [String.toList_singleton] using congrArg String.toList hp
  exact hcd (List.cons.inj hh).1

theorem fixedPrefix_ne (a b x y : String)
    (hlen : a.toList.length = b.toList.length) (hxy : x ≠ y) :
    a ++ x ≠ b ++ y := by
  intro h
  exact hxy
    (Tile.Construction.Passes.Delay.SpellingFields.string_fixed_prefix_inj a x b y hlen h).2

theorem state_head (s : DState) :
    ∃ tail : String, stateName s = String.singleton 'D' ++ tail := by
  cases hv : s.val with
  | idle phase =>
    refine ⟨"LY.I" ++ toString phase.val, ?_⟩
    simpa only [stateName, hv, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase.val)
        (show "DLY.I" = String.singleton 'D' ++ "LY.I" from rfl)
  | output phase first held seen =>
    refine ⟨"LY.O" ++ toString phase.val ++ (if first then "F" else "") ++
      "p" ++ bitName held ++ "s" ++ bitName seen, ?_⟩
    simpa only [stateName, hv, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase.val ++
        (if first then "F" else "") ++ "p" ++ bitName held ++ "s" ++ bitName seen)
        (show "DLY.O" = String.singleton 'D' ++ "LY.O" from rfl)

theorem key_head (k : DKey) :
    ∃ tail : String, keySpell k = String.singleton 'D' ++ tail := by
  cases k with
  | idle phase =>
    refine ⟨"LYi" ++ toString phase, ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase)
        (show "DLYi" = String.singleton 'D' ++ "LYi" from rfl)
  | deposit phase bit first final =>
    refine ⟨"LYd" ++ toString phase ++ "b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else ""), ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase ++ "b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else ""))
        (show "DLYd" = String.singleton 'D' ++ "LYd" from rfl)
  | dormant => exact ⟨"LYdormant", rfl⟩

theorem reset_head (token : ResetToken) :
    (∃ tail : String, Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token =
      String.singleton 'D' ++ tail) ∨
    Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token =
      "INVALID-DORMANT-STATE" := by
  cases token with
  | live k => exact Or.inl (key_head k)
  | dormant s =>
    cases hv : Tile.Construction.Passes.Delay.StateView.view s with
    | idle phase =>
      exact Or.inr (by
        simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell, hv])
    | output phase first held seen =>
      cases seen with
      | true =>
        exact Or.inr (by
          simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell, hv])
      | false =>
        cases held with
        | true =>
          apply Or.inl
          refine ⟨"LYdormantFZ", ?_⟩
          simpa only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
            hv, ↓reduceIte] using
            (show "DLYdormantFZ" =
              String.singleton 'D' ++ "LYdormantFZ" from rfl)
        | false =>
          apply Or.inl
          refine ⟨"LYdormant" ++ toString phase.val ++
            (if first then "F" else ""), ?_⟩
          simpa only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell, hv,
            Bool.false_eq_true, ↓reduceIte, String.append_assoc] using
            congrArg (fun x : String => x ++ toString phase.val ++
              (if first then "F" else ""))
              (show "DLYdormant" =
                String.singleton 'D' ++ "LYdormant" from rfl)

theorem stateField_ne (s : DState) (c : Char) (hc : 'D' ≠ c)
    (u v : String) :
    stateName s ++ u ≠ String.singleton c ++ v := by
  obtain ⟨tail, ht⟩ := state_head s
  rw [ht, String.append_assoc]
  exact firstChar_ne 'D' c hc (tail ++ u) v

theorem keyField_ne (k : DKey) (c : Char) (hc : 'D' ≠ c)
    (u v : String) :
    keySpell k ++ u ≠ String.singleton c ++ v := by
  obtain ⟨tail, ht⟩ := key_head k
  rw [ht, String.append_assoc]
  exact firstChar_ne 'D' c hc (tail ++ u) v

theorem resetField_ne (token : ResetToken) (c : Char)
    (hD : 'D' ≠ c) (hI : 'I' ≠ c) (u v : String) :
    Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token ++ u ≠
      String.singleton c ++ v := by
  rcases reset_head token with ⟨tail, ht⟩ | ht
  · rw [ht, String.append_assoc]
    exact firstChar_ne 'D' c hD (tail ++ u) v
  · rw [ht, show "INVALID-DORMANT-STATE" =
      String.singleton 'I' ++ "NVALID-DORMANT-STATE" from rfl,
      String.append_assoc]
    exact firstChar_ne 'I' c hI ("NVALID-DORMANT-STATE" ++ u) v

/-- Character-level helper for the public source-field lemma. A source DELAY state/key/reset field
cannot agree with a foreign field beginning outside D/I, after arbitrary equal-width prefixes
and before arbitrary suffixes. The I alternative preserves the actual raw
dormant-token fallback; no StockLabel assumption is hidden here. -/
theorem structuralField_ne (field : InternalField)
    (a b : String) (hlen : a.toList.length = b.toList.length)
    (c : Char) (hD : 'D' ≠ c) (hI : 'I' ≠ c) (u v : String) :
    a ++ fieldSpell field ++ u ≠ b ++ String.singleton c ++ v := by
  have hfield : fieldSpell field ++ u ≠ String.singleton c ++ v := by
    rcases field with s | (k | token)
    · exact stateField_ne s c hD u v
    · exact keyField_ne k c hD u v
    · exact resetField_ne token c hD hI u v
  simpa only [String.append_assoc] using
    fixedPrefix_ne a b _ _ hlen hfield

theorem sourceStateName_eq (p : Parity) (s : DState) :
    sourceStateName p s = paritySpell p ++ ":k" ++ stateName s := by
  cases p <;> rfl

theorem parity_length (p : Parity) :
    (paritySpell p).toList.length = 1 := by
  cases p <;> rfl

theorem tdm_parity_length (p : Tile.Construction.Passes.Tdm.Core.Parity) :
    (Tile.Construction.Passes.Tdm.Core.parityName p).toList.length = 1 := by
  cases p <;> rfl

theorem tdm_pass_head (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    Tile.Construction.Passes.Tdm.Core.passName j =
      String.singleton 'T' ++ ("DM." ++ toString (j.val + 1)) := by
  simpa only [Tile.Construction.Passes.Tdm.Core.passName, String.append_assoc] using
    congrArg (fun x : String => x ++ toString (j.val + 1))
      (show "TDM." = String.singleton 'T' ++ "DM." from rfl)

/-- Source route-key field; the pass number stays symbolic. -/
theorem tdm_key_head (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    Tile.Construction.Passes.Tdm.RouteFamily.routeKey j =
      String.singleton 'T' ++ ("DM" ++ toString (j.val + 1)) := by
  simpa only [Tile.Construction.Passes.Tdm.RouteFamily.routeKey, String.append_assoc] using
    congrArg (fun x : String => x ++ toString (j.val + 1))
      (show "TDM" = String.singleton 'T' ++ "DM" from rfl)

theorem ForeignHead.append {s : String} (h : ForeignHead s)
    (x : String) : ForeignHead (s ++ x) := by
  obtain ⟨c, tail, hD, hI, hs⟩ := h
  refine ⟨c, tail ++ x, hD, hI, ?_⟩
  simp only [hs, String.append_assoc]

/-- Case analysis of the semantic renderer, not the TRAVEL state table. -/
theorem trv_render_head (a : Tile.Construction.Travel.TrvControl.StateName) :
    ForeignHead (Tile.Construction.Travel.TrvControl.renderStateName a) := by
  cases a with
  | q n =>
    exact (show ForeignHead "TRV.q" from
      ⟨'T', "RV.q", by decide, by decide, by decide⟩).append (toString n)
  | header mu =>
    cases mu with
    | D => exact ⟨'T', "RV.HD", by decide, by decide, by decide⟩
    | T => exact ⟨'T', "RV.HT", by decide, by decide, by decide⟩
  | final key =>
    exact (show ForeignHead "TRV.END." from
      ⟨'T', "RV.END.", by decide, by decide, by decide⟩).append
      (Tile.Construction.Travel.TrvControl.renderFinalKey key)

/-- Case analysis of the semantic renderer, not the LFT1 state table. -/
theorem lft1_render_head (a : Tile.Construction.Passes.Lift.Lft1Control.StateName) :
    ForeignHead (Tile.Construction.Passes.Lift.Lft1Control.renderStateName a) := by
  cases a with
  | q n =>
    exact (show ForeignHead "LFT1.q" from
      ⟨'L', "FT1.q", by decide, by decide, by decide⟩).append (toString n)
  | header => exact ⟨'L', "FT1.H", by decide, by decide, by decide⟩
  | final key =>
    exact (show ForeignHead "LFT1.END." from
      ⟨'L', "FT1.END.", by decide, by decide, by decide⟩).append
      (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey key)

theorem trv_key_head (k : Tile.Construction.Travel.TrvKey.Key) :
    ForeignHead (Tile.Construction.Travel.TrvKey.keyName k) := by
  obtain ⟨tail, hk⟩ := Tile.Construction.Passes.Delay.DepositTravelQueries.key_prefix k
  simpa only [hk] using
    (show ForeignHead "TRV" from
      ⟨'T', "RV", by decide, by decide, by decide⟩).append tail

theorem lft1_key_head (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    ForeignHead (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k) := by
  cases k with
  | D => exact ⟨'L', "FT1D", by decide, by decide, by decide⟩
  | T => exact ⟨'L', "FT1T", by decide, by decide, by decide⟩

theorem dormant_field_head (s : String) :
    ForeignHead ("dormant-" ++ s) :=
  (show ForeignHead "dormant-" from
    ⟨'d', "ormant-", by decide, by decide, by decide⟩).append s

theorem dormant_bad_head : ForeignHead "dormant-bad" :=
  ⟨'d', "ormant-bad", by decide, by decide, by decide⟩

/-- Only the Option/FinalKey result is destructed, not the state. -/
theorem trv_reset_head (s : Tile.Construction.Travel.TrvControl.State) :
    ForeignHead (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
  cases hf : Tile.Construction.Travel.TrvControl.finalKey s with
  | none =>
    simpa only [Tile.Construction.Travel.TrvSpelling.resetTokenSpell, hf] using
      dormant_field_head (Tile.Construction.Travel.TrvControl.sourceStateName s)
  | some key =>
    cases key with
    | live k =>
      simpa only [Tile.Construction.Travel.TrvSpelling.resetTokenSpell, hf] using trv_key_head k
    | dormantBad =>
      simpa only [Tile.Construction.Travel.TrvSpelling.resetTokenSpell, hf] using dormant_bad_head

theorem lft1_reset_head (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ForeignHead (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s) := by
  cases hf : Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none =>
    simpa only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, hf] using
      dormant_field_head (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s)
  | some key =>
    cases key with
    | D =>
      simpa only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, hf,
        Tile.Construction.Passes.Lift.Lft1Route.routeKeyName] using lft1_key_head .D
    | T =>
      simpa only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, hf,
        Tile.Construction.Passes.Lift.Lft1Route.routeKeyName] using lft1_key_head .T
    | dormantBad =>
      simpa only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, hf] using
          dormant_bad_head

theorem q6_reset_head (k : Tile.Construction.Prefix.PrefixStructuralReader.ResetKey) :
    ForeignHead (Tile.Construction.Prefix.Spelling.resetKeySpell k) := by
  cases k with
  | complete => exact ⟨'Q', "6SER-complete", by decide, by decide, by decide⟩
  | dormant s => exact dormant_field_head (Tile.Construction.Prefix.State.sourceName s)

theorem probe_reset_head (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    ForeignHead (Tile.Construction.Prefix.ProbeReader.resetKeySpell k) := by
  cases k with
  | continueKey => exact ⟨'c', "ontinue", by decide, by decide, by decide⟩
  | terminalKey => exact ⟨'t', "erminal", by decide, by decide, by decide⟩
  | dormant s => exact dormant_field_head (Tile.Construction.Prefix.ProbeState.sourceName s)

theorem foreign_head (f : ForeignField) :
    ForeignHead (foreignSpell f) := by
  cases f with
  | trvState s => exact trv_render_head (Tile.Construction.Travel.TrvControl.stateName s)
  | lft1State s => exact lft1_render_head (Tile.Construction.Passes.Lift.Lft1Control.stateName s)
  | lftCopyState j =>
    exact (show ForeignHead "LFT." from
      ⟨'L', "FT.", by decide, by decide, by decide⟩).append
      (toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j))
  | tdmState j =>
    exact ⟨'T', "DM." ++ toString (j.val + 1),
      by decide, by decide, tdm_pass_head j⟩
  | tdnState j =>
    exact (show ForeignHead "TDN." from
      ⟨'T', "DN.", by decide, by decide, by decide⟩).append
      (toString (j.val + 1))
  | q6State s =>
    obtain ⟨tail, hs⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
    simpa only [foreignSpell, hs] using
      (show ForeignHead "Q6SER." from
        ⟨'Q', "6SER.", by decide, by decide, by decide⟩).append tail
  | probeState s =>
    obtain ⟨tail, hs⟩ := Tile.Construction.Prefix.PrefixeTypedProbe.probe_name_stem s
    simpa only [foreignSpell, hs] using
      (show ForeignHead "P" from
        ⟨'P', "", by decide, by decide, by decide⟩).append tail
  | trvKey k => exact trv_key_head k
  | trvReset s => exact trv_reset_head s
  | lft1Key k => exact lft1_key_head k
  | lft1Reset s => exact lft1_reset_head s
  | lftCopyKey j =>
    exact (show ForeignHead "LFT" from
      ⟨'L', "FT", by decide, by decide, by decide⟩).append
      (toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j))
  | tdmKey j =>
    exact ⟨'T', "DM" ++ toString (j.val + 1),
      by decide, by decide, tdm_key_head j⟩
  | tdnKey j =>
    by_cases hj : j.val < 11
    · simpa only [foreignSpell, Tile.Construction.Passes.Tdn.Core.keyName, if_pos hj] using
        (show ForeignHead "TDN" from
          ⟨'T', "DN", by decide, by decide, by decide⟩).append (toString (j.val + 1))
    · simpa only [foreignSpell, Tile.Construction.Passes.Tdn.Core.keyName, if_neg hj] using
        (show ForeignHead "Q6SER-land" from
          ⟨'Q', "6SER-land", by decide, by decide, by decide⟩)
  | q6Reset k => exact q6_reset_head k
  | probeReset k => exact probe_reset_head k

/-- PRIMARY SHARED LEMMA: actual source field separation, with no
foreign-head, stock, codebook, or separation premise. Prefix lengths
specify where the fields begin; both tails remain arbitrary. -/
theorem structuralField_ne_foreign
    (field : InternalField) (foreign : ForeignField)
    (a b : String) (hlen : a.toList.length = b.toList.length)
    (u v : String) :
    a ++ fieldSpell field ++ u ≠ b ++ foreignSpell foreign ++ v := by
  obtain ⟨c, tail, hD, hI, hs⟩ := foreign_head foreign
  have h := structuralField_ne field a b hlen c hD hI u (tail ++ v)
  simpa only [hs, String.append_assoc] using h

theorem resetStart_ne_tdm
    (mu : Mode) (p : Parity) (token : ResetToken)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (nu : Tile.Construction.Passes.Tdm.Core.Mode)
    (q : Tile.Construction.Passes.Tdm.Core.Parity) :
    Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell mu p token ≠
      Tile.Construction.Passes.Tdm.RouteFamily.resetStart j nu q := by
  let a := "c43-r1-reset-start[" ++ paritySpell p ++ ","
  let b := "c43-r1-reset-start[" ++ Tile.Construction.Passes.Tdm.Core.parityName q ++ ","
  have hlen : a.toList.length = b.toList.length := by
    simp only [a, b, String.toList_append, List.length_append,
      parity_length, tdm_parity_length]
  have h := structuralField_ne_foreign (.inr (.inr token)) (.tdmKey j)
    a b hlen ("]~" ++ modeSpell mu) ("]" ++ (if nu then "~T" else "~D"))
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
    Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
        Tile.Construction.Passes.Tdm.Core.modeSpell]
  simpa only [a, b, fieldSpell, foreignSpell, String.append_assoc] using h

end Tile.Construction.Passes.Delay.FieldGrammar

namespace Tile.Construction.Passes.Delay.FieldGrammar

end Tile.Construction.Passes.Delay.FieldGrammar



end

-- source: Tile.Construction.Passes.Tdm.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp)

open Tile.Construction.Passes.Tdm.StationRef (spellM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem mode_suffix_fs (μ : Mode) (base : String) : FrameSafe (base ++ modeStr μ) :=
  fs_append _ _ (by cases μ <;> decide) (by cases μ <;> decide)

theorem modeSpell_fs (μ : Mode) (base : String) :
    FrameSafe (Tile.Construction.Passes.Tdm.Core.modeSpell μ base) := mode_suffix_fs μ base

theorem spellM_fs (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    FrameSafe (spellM jm μ p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
      left
      dsimp only [spellM, Tile.Construction.Family.F0Tdm.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | guide g => cases g <;> exact modeSpell_fs μ _
  | _ => exact modeSpell_fs μ _

theorem spellGM_fs (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true) :
    FrameSafe (spellGM jm μ γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p false l hm
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p b l hm

end Tile.Construction.Passes.Tdm.ComponentOrient



end

-- source: Tile.Construction.Passes.Tdm.DelaySeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace DelayFields

theorem append {a b : String} (ha : NoM a) (hb : NoM b) : NoM (a ++ b) := by
  simpa only [NoM, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem decimal (n : Nat) : NoM (toString n) := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'M' (by simpa using h)
  exact (by decide : ('M' : Char).isDigit ≠ true) hd

theorem conditional (p : Prop) [Decidable p] {a b : String}
    (ha : NoM a) (hb : NoM b) : NoM (if p then a else b) := by
  split <;> assumption

theorem state (s : Tile.Construction.Passes.Delay.Control.DState) :
    NoM (Tile.Construction.Passes.Delay.Control.stateName s) := by
  cases hv : s.val <;> dsimp only [Tile.Construction.Passes.Delay.Control.stateName] <;> rw [hv]
  all_goals dsimp only [Tile.Construction.Passes.Delay.Control.bitName]
  all_goals ((
                repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                    first
                        | with_reducible_and_instances
                            apply Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.append
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.decimal _
                        | with_reducible apply @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.conditional
                        | simp [Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.NoM]))))

theorem parity (p : Tile.Construction.Passes.Delay.Control.Parity) :
    NoM (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) := by
  cases p <;> simp [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, NoM]

theorem mode (mu : Tile.Construction.Passes.Delay.Control.Mode) :
    NoM (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) := by
  cases mu <;> simp [Tile.Construction.Passes.Delay.WestSpelling.modeSpell, NoM]

theorem bit (b : Bool) : NoM (Tile.Construction.Passes.Delay.WestSpelling.bitSpell b) := by
  cases b <;> simp [Tile.Construction.Passes.Delay.WestSpelling.bitSpell, NoM]

theorem sourceState (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState) :
        NoM (Tile.Construction.Passes.Delay.Control.sourceStateName p s) := by
  rw [Tile.Construction.Passes.Delay.FieldGrammar.sourceStateName_eq]
  exact append (append (parity p) (by simp [NoM])) (state s)

theorem key (k : Tile.Construction.Passes.Delay.Control.DKey) :
    NoM (Tile.Construction.Passes.Delay.WestSpelling.keySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.keySpell]
  all_goals try dsimp only [Tile.Construction.Passes.Delay.WestSpelling.bitSpell]
  all_goals ((
                repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                    first
                        | with_reducible_and_instances
                            apply Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.append
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.decimal _
                        | with_reducible apply @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.conditional
                        | simp [Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.NoM]))))

theorem transition (tr : Tile.Construction.Passes.Delay.Core.Transition) :
    NoM (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.state _
              | with_reducible
                  exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.sourceState _ _
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.parity _
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.mode _
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.bit _
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.key _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                    first
                        | with_reducible_and_instances
                            apply Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.append
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.decimal _
                        | with_reducible apply @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.conditional
                        | simp [Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.NoM]))))))

theorem store (e : Tile.Construction.Passes.Delay.Core.StoreEdge) :
    NoM (Tile.Construction.Passes.Delay.NorthSpelling.storeEdgeSpell e) := by
  cases e <;> simp [Tile.Construction.Passes.Delay.NorthSpelling.storeEdgeSpell, NoM]

theorem north (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (g : Tile.Construction.Passes.Delay.Core.NorthPort) :
    NoM (Tile.Construction.Passes.Delay.NorthSpelling.spell mu g) := by
  cases g <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  all_goals ((
                repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.transition _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.store _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                              first
                                  | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.state _
                                  | with_reducible
                                      exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.sourceState _ _
                                  | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.parity _
                                  | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.mode _
                                  | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.bit _
                                  | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.key _
                                  | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                                        first
                                            | with_reducible_and_instances
                                                apply Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.append
                                            | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.decimal _
                                            | with_reducible apply @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.conditional
                                            | simp [Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.NoM]))))))))

theorem guide (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState)
        (g : Tile.Construction.Passes.Delay.Core.GuidePort) :
    NoM (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell mu p s g) := by
  cases g <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
  all_goals ((
                repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.state _
                        | with_reducible
                            exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.sourceState _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.parity _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.mode _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.bit _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.key _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                              first
                                  | with_reducible_and_instances
                                      apply Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.append
                                  | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.decimal _
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.conditional
                                  | simp [Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.NoM]))))))

theorem west (g : Tile.Construction.Passes.Delay.West.WestLabel) :
    NoM (Tile.Construction.Passes.Delay.WestSpelling.spell g) := by
  cases hp : g.port <;>
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.portSpell] <;>
    rw [hp]
  all_goals dsimp only []
  all_goals ((
                repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.state _
                        | with_reducible
                            exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.sourceState _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.parity _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.mode _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.bit _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.key _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                              first
                                  | with_reducible_and_instances
                                      apply Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.append
                                  | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.decimal _
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.conditional
                                  | simp [Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.NoM]))))))

theorem route (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) (g :
        Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoM (Tile.Construction.Passes.Delay.Spelling.routeSpell mu p k g) := by
  cases g <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals ((
                repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.state _
                        | with_reducible
                            exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.sourceState _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.parity _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.mode _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.bit _
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.key _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                              first
                                  | with_reducible_and_instances
                                      apply Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.append
                                  | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.decimal _
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.conditional
                                  | simp [Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.NoM]))))))

theorem gate (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    NoM (Tile.Construction.Passes.Delay.Spelling.gateSpell mu p) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.gateSpell]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.state _
              | with_reducible
                  exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.sourceState _ _
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.parity _
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.mode _
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.bit _
              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.key _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                    first
                        | with_reducible_and_instances
                            apply Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.append
                        | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.decimal _
                        | with_reducible apply @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.conditional
                        | simp [Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.NoM]))))))

/-- All original DELAY labels except reset-start omit M.  Reset-start is
kept separate: its INVALID-DORMANT-STATE fallback does contain M, so no
global no-M assertion about DELAY is made. -/
theorem ordinary_noM (g : Tile.Construction.Passes.Delay.Core.Label)
    (notReset : ∀ mu p token, g ≠ .resetStart mu p token) :
    'M' ∉ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  change NoM _
  cases g with
  | north mu g => exact north mu g
  | guide mu p s g => exact guide mu p s g
  | excursion mu p k g => change NoM "UNUSED-EXCURSION-LABEL"; simp [NoM]
  | resetStart mu p token => exact (notReset mu p token rfl).elim
  | west g => exact west g
  | route mu p k g => exact route mu p k g
  | gate mu p => exact gate mu p

theorem AwayReset.literal {s : String}
    (h : ¬ s.toList <+: resetHead.toList ∧ ¬ resetHead.toList <+: s.toList) : AwayReset s :=
  ⟨s,"",h,(String.append_empty).symm⟩

theorem AwayReset.append {s : String} (h : AwayReset s) (rest : String) :
    AwayReset (s ++ rest) := by
  obtain ⟨head,tail,hsep,rfl⟩ := h
  exact ⟨head,tail ++ rest,hsep,String.append_assoc⟩

theorem AwayReset.ne {s : String} (h : AwayReset s) (rest : String) :
    s ≠ resetHead ++ rest := by
  obtain ⟨head,tail,hsep,rfl⟩ := h
  intro equal
  have hp : head.toList <+: (resetHead ++ rest).toList := by
    rw [← equal,String.toList_append]
    exact List.prefix_append _ _
  have hq : resetHead.toList <+: (resetHead ++ rest).toList := by
    rw [String.toList_append]
    exact List.prefix_append _ _
  exact (List.prefix_or_prefix_of_prefix hp hq).elim hsep.1 hsep.2

/-- Every non-reset station constructor has a literal head incomparable
with reset-start.  Shears are parsed at their own outer source constructor. -/
theorem station_away_reset (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) (notReset : l ≠ .reset) :
    AwayReset (Tile.Construction.Passes.Tdm.StationRef.spellM jm mu p b l) := by
  cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›)
  all_goals try exact (notReset rfl).elim
  all_goals
    dsimp only [Tile.Construction.Passes.Tdm.StationRef.spellM,
        Tile.Construction.Passes.Tdm.StationRef.spellBaseM,
      Tile.Construction.Passes.Tdm.North.lo,Tile.Construction.Passes.Tdm.North.localLab,
          Tile.Construction.Passes.Tdm.North.transitionLab,
      Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
          Tile.Construction.Passes.Tdm.North.bridgeLab,
      Tile.Construction.Passes.Tdm.North.sa,Tile.Construction.Passes.Tdm.Core.modeSpell,
          Tile.Construction.Passes.Tdm.Core.guidePortSpell,
      Tile.Construction.Family.F0Tdm.shearSpelling]
    ((
        repeat (first
            | exact AwayReset.literal (by decide)
            | apply AwayReset.append)))

theorem reset_spell_head (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    ∃ rest, Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell mu p token = resetHead ++
        rest := by
  have regroup (a b c d e : String) :
      resetHead ++ a ++ b ++ c ++ d ++ e = resetHead ++ (a ++ b ++ c ++ d ++ e) := by
    simp only [String.append_assoc]
  exact ⟨_,regroup (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) ","
    (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token) "]~"
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu)⟩

/-- The reset fallback is retained in its original domain.  At the only
matching constructor head, the D/I-versus-T source field theorem separates
it from TDM's key; every other constructor has a different literal head. -/
theorem reset_ne (dmu : Tile.Construction.Passes.Delay.Control.Mode)
    (dp : Tile.Construction.Passes.Delay.Control.Parity)
    (token : Tile.Construction.Passes.Delay.Core.ResetToken)
        (jm : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Bool) (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab) :
    Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token ≠
      Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma := by
  have each (p b : Bool) (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token ≠
        Tile.Construction.Passes.Tdm.StationRef.spellM jm mu p b l := by
    by_cases hr : l = .reset
    · subst l
      change Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token ≠
        Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling jm mu p
      have commaTdm (s : String) : s ++ "," ++ "TDM" = s ++ ",TDM" := by
        rw [String.append_assoc]
        rfl
      simpa only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
        Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
        Tile.Construction.Passes.Tdm.Core.modeSpell,← String.append_assoc,commaTdm] using
        Tile.Construction.Passes.Delay.FieldGrammar.resetStart_ne_tdm dmu dp token jm mu p
    · obtain ⟨tail,head⟩ := reset_spell_head dmu dp token
      intro equal
      exact (station_away_reset jm mu p b l hr).ne tail (equal.symm.trans head)
  cases gamma with
  | rdr j p l => exact each p false l
  | prv j p b l => exact each p b l

theorem reset_safe (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell mu p token) := by
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
  rw [String.append_assoc]
  apply Tile.Construction.Travel.TrvComponentOrient.fs_append
  · cases mu <;> decide
  · cases mu <;> decide

theorem framed_reset_ne (dmu : Tile.Construction.Passes.Delay.Control.Mode)
    (dp : Tile.Construction.Passes.Delay.Control.Parity)
    (token : Tile.Construction.Passes.Delay.Core.ResetToken)
        (jm : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Bool) (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
    (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token) ≠
      Tile.Construction.Frames.Frozen.label k (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu
          gamma) := by
  intro equal
  have both := Tile.Construction.Travel.TrvComponentOrient.frame_eq (reset_safe dmu dp token)
    (Tile.Construction.Passes.Tdm.ComponentOrient.spellGM_fs jm mu gamma canonical) equal
  exact reset_ne dmu dp token jm mu gamma both.2

theorem render_noM (s : String) (j : Fin 4) (h : NoM s) :
    NoM (Tile.Construction.Family.F0DelayTagged.render (s,j)) := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.render]
  split
  · exact h
  · exact append (append h (by simp [NoM])) (decimal j.val)

theorem boundary_ordinary_noM (g : Tile.Construction.Passes.Delay.Core.Label)
    (notReset : ∀ mu p token, g ≠ .resetStart mu p token) (j : Fin 4) :
    NoM (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  have base : NoM (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
    cases g with
    | gate mu p =>
        change NoM (Tile.Construction.Family.F0DelayTagged.gateBase mu p)
        dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
        ((
            repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                first
                    | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.state _
                    | with_reducible
                        exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.sourceState _ _
                    | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.parity _
                    | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.mode _
                    | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.bit _
                    | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.key _
                    | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.StationRegistration Tile.Construction.Passes.Tdm.StationRegistration.DelayFields Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock in (
                          first
                              | with_reducible_and_instances
                                  apply Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.append
                              | with_reducible exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.decimal _
                              | with_reducible apply @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.conditional
                              | simp [Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.NoM]))))))
    | resetStart mu p token => exact (notReset mu p token rfl).elim
    | _ => exact ordinary_noM _ notReset
  change NoM (Tile.Construction.Family.F0DelayTagged.render
    ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+j))
  exact render_noM _ _ base

/-- The installed normalized DELAY renderer keeps its intrinsic gate turn;
all non-gate ports use their actual outer frame. -/
theorem boundary_ne_proof (g : Tile.Construction.Passes.Delay.Core.Label)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Bool) (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
    (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true) (j k : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label k (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu
          gamma) := by
  by_cases hr : ∃ dmu dp token, g = .resetStart dmu dp token
  · obtain ⟨dmu,dp,token,rfl⟩ := hr
    have render : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.resetStart dmu dp token) j =
        Tile.Construction.Frames.Frozen.label j
            (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token) := by
      dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
          Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
            Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk]
      rw [zero_add]
      dsimp only [Tile.Construction.Family.F0DelayTagged.render,
          Tile.Construction.Frames.Frozen.label,Tile.Construction.Frames.Frozen.suffix,
        Tile.Construction.Passes.Delay.Spelling.spell]
      split_ifs <;> simp only [String.append_empty,String.append_assoc]
    rw [render]
    exact framed_reset_ne dmu dp token jm mu gamma canonical j k
  · have left := boundary_ordinary_noM g
      (by intro dmu dp token equal; exact hr ⟨dmu,dp,token,equal⟩) j
    have right : 'M' ∈ (Tile.Construction.Frames.Frozen.label k
        (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma)).toList := by
      rw [Tile.Construction.Frames.Frozen.label,String.toList_append]
      exact List.mem_append_left _ (Tile.Construction.Passes.Tdm.CrossOrient.tdm_station_M jm mu
          gamma canonical)
    intro equal
    apply left
    rw [equal]
    exact right

end DelayFields

end Tile.Construction.Passes.Tdm.StationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.StationRegistration in
open Tile.Construction.Passes.Tdm.StationRegistration.DelayFields in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
theorem solution :
    ∀ (g : Tile.Construction.Passes.Delay.Core.Label)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Bool) (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
    (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true) (j k : Fin 4),
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label k (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu
          gamma) :=
  @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne_proof
end
