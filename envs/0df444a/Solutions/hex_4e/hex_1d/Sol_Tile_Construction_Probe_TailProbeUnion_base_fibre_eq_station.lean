-- Prove2me | solution 1 for Tile.Construction.Probe.TailProbeUnion.base_fibre_eq_station
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:55:59.274704+00:00
-- url     : https://prove2.me/submissions/f5f2b01c-4cd7-4cf3-965e-cb7276bc5a3f

import Definitions.hex_99.hex_2a.Def_Tile_Construction_Probe_SpellFaithful3_grp
import Definitions.hex_2f.hex_62.Def_Tile_Construction_Prefix_ProbeTailSpellReflect
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_c6.hex_f2.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_base_fibre_mem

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

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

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

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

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

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | continueKey => rfl
  | terminalKey => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
label. Symbolic: no label, state or index is enumerated beyond constructor cases. -/
theorem labelSpell_eq (l : Label) : labelSpell l = String.ofList (labelChars l) := by
  cases l with
  | north port => exact northPortSpell_eq port
  | guide p s port => exact guidePortSpell_eq p s port
  | resetStart p key =>
      dsimp only [labelSpell, labelChars]
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, String.ofList_append, paritySpell_eq, resetKeySpell_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Family.OwnedSpellInjFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

theorem free_of_all {a : List Char} (h : a.all fldB = true) : Free a :=
  fun c hc => List.all_eq_true.mp h c hc

theorem free_append {a b : List Char} (ha : Free a) (hb : Free b) : Free (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_bits : ∀ w : List Bool, Free (bitsChars w)
  | [] => free_of_all (by decide)
  | false :: xs =>
      show Free (['0'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)
  | true :: xs =>
      show Free (['1'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)

end Tile.Construction.Family.OwnedSpellInjFree



end

-- source: Tile.Construction.Family.OwnedSpellInjFields
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

/-- **Field separation.** Two `P`-lists, each followed by a character outside `P`, that give
the same list are equal, and so are the remainders. -/
theorem sep_gen {P : Char → Prop} {d d' : Char} {r r' : List Char}
    (hd : ¬ P d) (hd' : ¬ P d') :
    ∀ a a' : List Char, (∀ c ∈ a, P c) → (∀ c ∈ a', P c) →
      a ++ d :: r = a' ++ d' :: r' → a = a' ∧ d :: r = d' :: r' := by
  intro a
  induction a with
  | nil =>
      intro a' _ ha' h
      cases a' with
      | nil => exact ⟨rfl, h⟩
      | cons c a' =>
          have h : d :: r = c :: (a' ++ d' :: r') := h
          have h1 : d = c := (List.cons.inj h).1
          subst h1
          exact absurd (ha' _ (List.mem_cons.mpr (Or.inl rfl))) hd
  | cons c a ih =>
      intro a' ha ha' h
      cases a' with
      | nil =>
          have h : c :: (a ++ d :: r) = d' :: r' := h
          have h1 : c = d' := (List.cons.inj h).1
          subst h1
          exact absurd (ha _ (List.mem_cons.mpr (Or.inl rfl))) hd'
      | cons c' a' =>
          have h : c :: (a ++ d :: r) = c' :: (a' ++ d' :: r') := h
          obtain ⟨h1, h2⟩ := List.cons.inj h
          obtain ⟨h3, h4⟩ := ih a' (fun x hx => ha x (List.mem_cons.mpr (Or.inr hx)))
            (fun x hx => ha' x (List.mem_cons.mpr (Or.inr hx))) h2
          exact ⟨by rw [h1, h3], h4⟩

/-- Separation of a delimiter-free field from a following `,` or `]`. -/
theorem field_sep {a a' : List Char} {d : Char} {r r' : List Char}
    (ha : Free a) (ha' : Free a') (hd : fldB d = false)
    (h : a ++ d :: r = a' ++ d :: r') : a = a' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => fldB c = true) (by simp [hd]) (by simp [hd])
    a a' ha ha' h
  exact ⟨h1, (List.cons.inj h2).2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := congrArg String.ofList h
  simpa using h'

theorem nat_sep {n n' : ℕ} {d : Char} {r r' : List Char} (hd : d.isDigit = false)
    (h : natChars n ++ d :: r = natChars n' ++ d :: r') : n = n' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => c.isDigit = true) (by simp [hd]) (by simp [hd])
    _ _ (digits_isDigit n) (digits_isDigit n') h
  exact ⟨toDigits_inj h1, (List.cons.inj h2).2⟩

theorem parity_sep {p p' : Parity} {d : Char} {r r' : List Char}
    (h : parityChars p ++ d :: r = parityChars p' ++ d :: r') : p = p' ∧ r = r' := by
  cases p <;> cases p'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show 'e' :: d :: r = 'o' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show 'o' :: d :: r = 'e' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem bool_sep {b b' : Bool} {d : Char} {r r' : List Char}
    (h : boolChars b ++ d :: r = boolChars b' ++ d :: r') : b = b' ∧ r = r' := by
  cases b <;> cases b'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show '0' :: d :: r = '1' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show '1' :: d :: r = '0' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem dir_inj {b b' : Bool} {r r' : List Char}
    (h : dirChars b ++ r = dirChars b' ++ r') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd (List.cons.inj (show 'i' :: 'n' :: r = 'o' :: 'u' :: 't' :: r' from h)).1
      (by decide)
  · exact absurd (List.cons.inj (show 'o' :: 'u' :: 't' :: r = 'i' :: 'n' :: r' from h)).1
      (by decide)
  · rfl

theorem bitsChars_inj : ∀ w w' : List Bool, bitsChars w = bitsChars w' → w = w'
  | [], [], _ => rfl
  | [], false :: ys, h => by
      have h : ([] : List Char) = '0' :: bitsChars ys := h
      cases h
  | [], true :: ys, h => by
      have h : ([] : List Char) = '1' :: bitsChars ys := h
      cases h
  | false :: xs, [], h => by
      have h : '0' :: bitsChars xs = ([] : List Char) := h
      cases h
  | true :: xs, [], h => by
      have h : '1' :: bitsChars xs = ([] : List Char) := h
      cases h
  | false :: xs, false :: ys, h => by
      have h : '0' :: bitsChars xs = '0' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | true :: xs, true :: ys, h => by
      have h : '1' :: bitsChars xs = '1' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | false :: xs, true :: ys, h =>
      absurd (List.cons.inj (show '0' :: bitsChars xs = '1' :: bitsChars ys from h)).1
        (by decide)
  | true :: xs, false :: ys, h =>
      absurd (List.cons.inj (show '1' :: bitsChars xs = '0' :: bitsChars ys from h)).1
        (by decide)

end Tile.Construction.Family.OwnedSpellInjFields



end

-- source: Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Family.OwnedSpellInjFree (Free fldB free_append free_of_all free_bool)

open Tile.Construction.Family.OwnedSpellInjFields (nth field_sep nat_sep parity_sep bool_sep dir_inj)

/-- The two source grammars use the same recursive bit-word encoding. -/
theorem bitsChars_eq : ∀ w : List Bool,
    bitsChars w = Tile.Construction.Family.OwnedSpellInjChars.bitsChars w
  | [] => rfl
  | false :: xs => by
      change '0' :: bitsChars xs = '0' :: Tile.Construction.Family.OwnedSpellInjChars.bitsChars xs
      rw [bitsChars_eq xs]
  | true :: xs => by
      change '1' :: bitsChars xs = '1' :: Tile.Construction.Family.OwnedSpellInjChars.bitsChars xs
      rw [bitsChars_eq xs]

theorem free_probe_bits (w : List Bool) : Free (bitsChars w) := by
  rw [bitsChars_eq]
  exact Tile.Construction.Family.OwnedSpellInjFree.free_bits w

theorem bits_inj (w w' : List Bool) (h : bitsChars w = bitsChars w') : w = w' := by
  rw [bitsChars_eq, bitsChars_eq] at h
  exact Tile.Construction.Family.OwnedSpellInjFields.bitsChars_inj w w' h

/-- PROBE names consist entirely of characters outside the field delimiters. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_probe_bits _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

theorem nameKey_eq (s : State) : nameKey (nameChars s) = nameIdx s := by
  cases s with
  | digits1 b p => cases b <;> rfl
  | ending b p => cases b <;> rfl
  | done b => cases b <;> rfl
  | _ => rfl

/-- PROBE source names determine the full semantic state, including borrow and prefix. -/
theorem name_inj {s s' : State} (h : nameChars s = nameChars s') : s = s' := by
  have hk := congrArg nameKey h
  rw [nameKey_eq, nameKey_eq] at hk
  cases s with
  | head =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | bad =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | start p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.start (Subtype.ext (bits_inj _ _ (List.append_cancel_left h)))
  | digits0 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.digits0 (Subtype.ext (bits_inj _ _ (List.append_cancel_left h)))
  | digits1 b p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := bool_sep h
      simp only [List.cons.injEq, true_and] at h
      have hp : p = p' := Subtype.ext (bits_inj _ _ h)
      subst hb hp
      rfl
  | ending b p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := bool_sep h
      simp only [List.cons.injEq, true_and] at h
      have hp : p = p' := Subtype.ext (bits_inj _ _ h)
      subst hb hp
      rfl
  | done b =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      exact congrArg State.done (bool_sep h).1

theorem name_sep {s s' : State} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : nameChars s ++ d :: r = nameChars s' ++ d :: r') : s = s' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := field_sep (free_name s) (free_name s') hd h
  exact ⟨name_inj h1, h2⟩

theorem state_sep {p p' : Parity} {s s' : State} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : stateChars p s ++ d :: r = stateChars p' s' ++ d :: r') :
    p = p' ∧ s = s' ∧ r = r' := by
  dsimp only [stateChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨hs, h⟩ := name_sep hd (List.cons.inj h).2
  exact ⟨hp, hs, h⟩

/-- A transition key followed by `,` determines the transition. -/
theorem transition_sep {tr tr' : Transition} {r r' : List Char}
    (h : transitionChars tr ++ ',' :: r = transitionChars tr' ++ ',' :: r') :
    tr = tr' ∧ r = r' := by
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨p', c', rb', wb', n'⟩ := tr'
  dsimp only [transitionChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨-, hc, h⟩ := state_sep (by decide) h
  obtain ⟨hr, h⟩ := bool_sep h
  obtain ⟨hw, h⟩ := bool_sep h
  obtain ⟨-, hn, hfin⟩ := state_sep (by decide) h
  subst hp hc hr hw hn
  exact ⟨rfl, hfin⟩

theorem storeKey_eq (e : StoreEdge) (r : List Char) :
    storeKey (storeEdgeChars e ++ r) = storeIdx e := by
  cases e <;> rfl

theorem storeEdge_sep {e e' : StoreEdge} {r r' : List Char}
    (h : storeEdgeChars e ++ r = storeEdgeChars e' ++ r') : e = e' ∧ r = r' := by
  have hk := congrArg storeKey h
  rw [storeKey_eq, storeKey_eq] at hk
  cases e <;> cases e' <;> simp [storeIdx] at hk <;>
    exact ⟨rfl, List.append_cancel_left h⟩

theorem resetKeyKey_eq (k : ResetKey) (r : List Char) :
    resetKeyKey (resetKeyChars k ++ r) = resetKeyIdx k := by
  cases k <;> rfl

/-- Reset-start key equality separates its semantic key from the following field. -/
theorem resetKey_sep {k k' : ResetKey} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : resetKeyChars k ++ d :: r = resetKeyChars k' ++ d :: r') :
    k = k' ∧ r = r' := by
  have hk := congrArg resetKeyKey h
  rw [resetKeyKey_eq, resetKeyKey_eq] at hk
  cases k with
  | continueKey =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | terminalKey =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | dormant s =>
      cases k' <;> simp [resetKeyIdx] at hk
      rename_i s'
      dsimp only [resetKeyChars] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := name_sep hd h
      exact ⟨congrArg ResetKey.dormant hs, h⟩

end Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields



end

-- source: Tile.Construction.Prefix.ProbeTailSpellReflectNorth
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSpellReflectNorth

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep bool_sep dir_inj)

theorem northKey_eq (g : NorthPort) : northKey (northPortChars g) = northIdx g := by
  cases g <;> rfl

/-- **The north-port spelling is injective.** -/
theorem north_inj {g g' : NorthPort} (h : northPortChars g = northPortChars g') : g = g' := by
  have hk := congrArg northKey h
  rw [northKey_eq, northKey_eq] at hk
  cases g with
  | lo p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      subst hp hs hn
      rfl
  | ln p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      obtain rfl : n = n' := Fin.ext hn
      subst hp hs
      rfl
  | bi p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | cp p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | branch p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | q p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | d p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | sa p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | store tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := storeEdge_sep h
      subst ht he
      rfl
  | northPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | evenJog tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | evenDrop tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | oddRepair tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | returnPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | bridge tr number outgoing =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' number' outgoing'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨hn, h⟩ := nat_sep (by decide) h
      have ho := dir_inj h
      obtain rfl : number = number' := Fin.ext hn
      subst ht ho
      rfl

end Tile.Construction.Prefix.ProbeTailSpellReflectNorth



end

-- source: Tile.Construction.Prefix.ProbeTailSpellReflect
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSpellReflect

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Prefix.ProbeTailSpellReflectNorth

open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep)

theorem guideKey_eq (p : Parity) (s : State) (port : GuidePort) :
    guideKey (guidePortChars p s port) = guideIdx port := by
  cases port <;> rfl

theorem guide_inj {p p' : Parity} {s s' : State} {port port' : GuidePort}
    (h : guidePortChars p s port = guidePortChars p' s' port') :
    p = p' ∧ s = s' ∧ port = port' := by
  have hk := congrArg guideKey h
  rw [guideKey_eq, guideKey_eq] at hk
  cases port with
  | entrance =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩
  | edge i =>
      cases port' <;> simp [guideIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact ⟨hp, hs, congrArg GuidePort.edge (Fin.ext hi)⟩
  | fork =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩

theorem labelKey_eq (l : Label) : labelKey (labelChars l) = labelIdx l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s port => cases port <;> rfl
  | resetStart p key => rfl

/-- The full PROBE character grammar is injective, without a stock-membership premise. -/
theorem labelChars_inj (l l' : Label) (h : labelChars l = labelChars l') : l = l' := by
  have hk := congrArg labelKey h
  rw [labelKey_eq, labelKey_eq] at hk
  cases l with
  | north g =>
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | guide p s port =>
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
      cases l' <;> simp [labelIdx] at hk
      rename_i p' key'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hq, -⟩ := resetKey_sep (by decide) h
      subst hp hq
      rfl

/-- Equal source String spellings force equal typed PROBE labels. This discharges
query-local spelling reflection for every label, including all station open faces. -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList,
    String.toList_ofList] at h2
  exact labelChars_inj l l' h2

end Tile.Construction.Prefix.ProbeTailSpellReflect



end

-- source: Tile.Construction.Prefix.ProbeResetLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeResetLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact image of all nonstation roles added by Probe private_inventory. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

end Tile.Construction.Prefix.ProbeResetLN



end

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

/-- Every retained reset tile comes from the existing complete reset grammar. -/
theorem reset_stock_subset : resetFamily.stock ⊆
    Tile.Construction.Prefix.ProbeResetLN.family.stock := by
  intro t ht
  obtain ⟨r, _, hr⟩ := (mem_reset_stock t).mp ht
  exact (Tile.Construction.Prefix.ProbeResetLN.mem_stock_iff t).mpr ⟨r, hr⟩

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.Probe.TailRouteReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.ProbeResetLN (Phase Port points producer firstPort finalPort finalDirection serialTile forkTile Role typedFaces)

/-- **Normal form of a serial tile**: output first, then input, nothing else. -/
theorem serial_eq (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i = fun e =>
      if e = outFace ph i then some (outPort q ph i)
      else if e = inFace ph i then some (inPort q ph i) else none := by
  funext e
  unfold serialTile outFace outPort inFace inPort prevPt
  by_cases h : i.val + 1 < (points ph).length <;> simp [h]

variable (S : System 3 Port) (hstock : S.tileSet = stockT) (hstr : ∀ l, 0 < S.glue.strength l)

include hstock hstr

end Tile.Construction.Probe.TailRouteReset



end

-- source: Tile.Construction.Probe.TailSpellReflectReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSpellReflectReset

open Tile.Construction.Prefix.ProbeResetLN

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep)

theorem phaseSpell_eq (p : Bool) (ph : Phase) :
    phaseStem p ph = String.ofList (phaseChars p ph) := by
  cases ph <;> dsimp only [phaseStem, phaseChars] <;>
    repeat rewrite [String.ofList_append]
  all_goals rewrite [paritySpell_eq]; rfl

/-- The character grammar is exactly the existing source String spelling. -/
theorem spell_eq (l : Port) : spell l = String.ofList (portChars l) := by
  cases l with
  | edge p ph i =>
      dsimp only [spell, portChars]
      repeat rewrite [String.ofList_append]
      rewrite [phaseSpell_eq, toString_eq]
      rfl
  | launch p =>
      dsimp only [spell, portChars]
      exact labelSpell_eq (.north (.lo (!p) .head 3))
  | lower p first =>
      cases first <;> dsimp only [spell, portChars] <;>
        repeat rewrite [String.ofList_append]
      all_goals
        rewrite [paritySpell_eq]
        simp only [String.append_assoc]
        rfl
  | r2 => rfl
  | _ =>
      dsimp only [spell, portChars]
      repeat rewrite [String.ofList_append]
      rewrite [paritySpell_eq]
      rfl

end Tile.Construction.Probe.TailSpellReflectReset



end

-- source: Tile.Construction.Probe.TailProbeUnionGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailProbeUnionGrammar

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeResetLN (Port)

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Probe.TailSpellReflectReset (portChars spell_eq)

open Tile.Construction.Family.OwnedSpellInjFields (nth)

theorem joint_probe (l : Label) : jointKey (labelChars l) = probeClass l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s g => cases g <;> rfl
  | resetStart p k => rfl

theorem joint_reset (r : Port) : jointKey (portChars r) = resetClass r := by
  cases r with
  | edge p ph i => cases ph <;> rfl
  | _ => rfl

/-- The continue input uses exactly the corresponding typed station reset-start spelling. -/
theorem continue_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.continueIn p) =
      labelSpell (.resetStart p .continueKey) := by
  rw [spell_eq, labelSpell_eq]
  congr 1
  simp only [portChars, labelChars, resetKeyChars, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The terminal input uses exactly the corresponding typed station reset-start spelling. -/
theorem terminal_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.terminalIn p) =
      labelSpell (.resetStart p .terminalKey) := by
  rw [spell_eq, labelSpell_eq]
  congr 1
  simp only [portChars, labelChars, resetKeyChars, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The head launch uses the opposite-parity station head spelling by definition. -/
theorem launch_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.launch p) =
      labelSpell (.north (.lo (!p) .head 3)) := rfl

/-- Every common spelling is one of the three intended aliases, with exact parameters. -/
theorem spell_eq_probe_cases (r : Port) (l : Label)
    (h : Tile.Construction.Prefix.ProbeResetLN.spell r = labelSpell l) :
    (∃ p, r = .continueIn p ∧ l = .resetStart p .continueKey) ∨
    (∃ p, r = .terminalIn p ∧ l = .resetStart p .terminalKey) ∨
    (∃ p, r = .launch p ∧ l = .north (.lo (!p) .head 3)) := by
  have hc := congrArg String.toList h
  rw [spell_eq, labelSpell_eq, String.toList_ofList, String.toList_ofList] at hc
  have hk := congrArg jointKey hc
  rw [joint_reset, joint_probe] at hk
  cases r with
  | continueIn p =>
      exact Or.inl ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((continue_alias p).symm.trans h)).symm⟩
  | terminalIn p =>
      exact Or.inr (Or.inl ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((terminal_alias p).symm.trans h)).symm⟩)
  | launch p =>
      exact Or.inr (Or.inr ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((launch_alias p).symm.trans h)).symm⟩)
  | _ => cases l <;> simp [resetClass, probeClass] at hk

end Tile.Construction.Probe.TailProbeUnionGrammar



end

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



end

-- source: Tile.Construction.Probe.TailProbeUnion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailProbeUnion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Probe.TailRouteProbeDecoder (D rface rcv)

open Tile.Construction.Probe.TailProbeUnionGrammar

/-- A reset-start handoff is outside the station receiver decoder's domain. -/
theorem decoded_resetStart_false (d : Direction 3) (p : Bool) (k : ResetKey)
    (v : PhysicalTile 3 Label) (h : D d (.resetStart p k) = some v) : False := by
  simp [D, rcv] at h

/-- The station's head-level LO receiver is below its producer, not above it. -/
theorem decoded_lo3_zp_false (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (v : PhysicalTile 3 Label) (h : D zp (.north (.lo p s 3)) = some v) : False := by
  simp [D, rface, zp, zm] at h

/-- A reset launch is exposed only on `zp`, including arbitrary serial indices. -/
theorem reset_launch_zp (r : Tile.Construction.Prefix.ProbeResetLN.Role) (e : Direction 3)
    (p : Bool)
    (h : Tile.Construction.Prefix.ProbeResetLN.typedFaces r e = some (.launch p)) : e = zp := by
  cases r with
  | serial q ph i =>
      change Tile.Construction.Prefix.ProbeResetLN.serialTile q ph i e = some (.launch p) at h
      rw [Tile.Construction.Probe.TailRouteReset.serial_eq] at h
      change (if e = Tile.Construction.Probe.TailRouteReset.outFace ph i then
        some (Tile.Construction.Probe.TailRouteReset.outPort q ph i)
        else if e = Tile.Construction.Probe.TailRouteReset.inFace ph i then
          some (Tile.Construction.Probe.TailRouteReset.inPort q ph i) else none) =
              some (.launch p) at h
      by_cases ho : e = Tile.Construction.Probe.TailRouteReset.outFace ph i
      · rw [if_pos ho] at h
        have hp := Option.some.inj h
        change (if i.val + 1 < (Tile.Construction.Prefix.ProbeResetLN.points ph).length then
          Tile.Construction.Prefix.ProbeResetLN.Port.edge q ph i.val
          else Tile.Construction.Prefix.ProbeResetLN.finalPort q ph) = .launch p at hp
        by_cases hn : i.val + 1 < (Tile.Construction.Prefix.ProbeResetLN.points ph).length
        · rw [if_pos hn] at hp
          cases hp
        · rw [if_neg hn] at hp
          have hph : ph = .head := by
            cases ph <;> simp only [Tile.Construction.Prefix.ProbeResetLN.finalPort] at hp
            all_goals first | rfl | cases hp
          subst hph
          simpa only [Tile.Construction.Probe.TailRouteReset.outFace, dif_neg hn,
            Tile.Construction.Prefix.ProbeResetLN.finalDirection] using ho
      · rw [if_neg ho] at h
        by_cases hi : e = Tile.Construction.Probe.TailRouteReset.inFace ph i
        · rw [if_pos hi] at h
          have hp := Option.some.inj h
          change (if i.val = 0 then Tile.Construction.Prefix.ProbeResetLN.firstPort q ph
            else Tile.Construction.Prefix.ProbeResetLN.Port.edge q ph (i.val - 1)) = .launch p at hp
          by_cases hz : i.val = 0
          · rw [if_pos hz] at hp
            cases ph <;> simp only [Tile.Construction.Prefix.ProbeResetLN.firstPort]
                            at hp <;> cases hp
          · rw [if_neg hz] at hp
            cases hp
        · rw [if_neg hi] at h
          cases h
  | fork q first =>
      simp only [Tile.Construction.Prefix.ProbeResetLN.typedFaces,
          Tile.Construction.Prefix.ProbeResetLN.forkTile] at h
      split_ifs at h <;> cases h
  | guard => cases h

/-- No complete reset-family tile answers a successful typed station query.
The retained physical reset is a subfamily, so this also excludes every
retained reset receiver without inspecting its keep predicate. -/
theorem reset_no_decoded_face (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hdec : D d l = some v) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Prefix.ProbeResetLN.family.stock)
    (hface : x d = some (labelSpell l)) : False := by
  obtain ⟨r, hr⟩ := (Tile.Construction.Prefix.ProbeResetLN.mem_stock_iff x).mp hx
  subst hr
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some (labelSpell l) at hface
  obtain ⟨g, hg, hspell⟩ := Option.map_eq_some_iff.mp hface
  rcases spell_eq_probe_cases g l hspell with
    ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
  · exact decoded_resetStart_false d p .continueKey v hdec
  · exact decoded_resetStart_false d p .terminalKey v hdec
  · have hd := reset_launch_zp r d p hg
    subst hd
    exact decoded_lo3_zp_false (!p) .head v hdec

/-- In the actual Z10B source, every decoded PROBE query has exactly the
receiver fibre of the repaired station component. Reset and seal aliases
are eliminated by their actual face directions. -/
theorem base_fibre_eq_station_proof (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hdec : D d l = some v) :
    Tile.Construction.FrameZero.Z10BStructural.base.fibre d (some (labelSpell l)) =
      Tile.Construction.FrameZero.Probe.stationFamily.fibre d (some (labelSpell l)) := by
  ext x
  constructor
  · intro hx
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp hx).2
    rcases Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem d (labelSpell l)
        (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l) x hx with
            hs | hr | ⟨_, hd, hl⟩
    · exact Tile.Construction.Family.Family.mem_fibre.mpr ⟨hs, hface⟩
    · exact False.elim (reset_no_decoded_face d l v hdec x
        (Tile.Construction.FrameZero.Probe.reset_stock_subset hr) hface)
    · have hlabel : l = .north (.lo false .head 3) :=
        Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective hl
      subst hlabel
      subst hd
      exact False.elim (decoded_lo3_zp_false false .head v hdec)
  · intro hx
    obtain ⟨hs, hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hface⟩
    apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock x).mpr
    right; right
    apply (Tile.Construction.FrameZero.Core.mem_core_stock x).mpr
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs))))

end Tile.Construction.Probe.TailProbeUnion



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Probe in
open Tile.Construction.Probe.TailProbeUnion in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Prefix.ProbeReader in
open Tile.Construction.Probe.TailRouteProbeDecoder (D rface rcv) in
theorem solution :
    ∀ (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hdec : D d l = some v),
    Tile.Construction.FrameZero.Z10BStructural.base.fibre d (some (labelSpell l)) =
      Tile.Construction.FrameZero.Probe.stationFamily.fibre d (some (labelSpell l)) :=
  @Tile.Construction.Probe.TailProbeUnion.base_fibre_eq_station_proof
end
