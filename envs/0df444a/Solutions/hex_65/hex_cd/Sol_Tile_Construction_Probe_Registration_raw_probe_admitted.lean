-- Prove2me | solution 1 for Tile.Construction.Probe.Registration.raw_probe_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:39:34.156032+00:00
-- url     : https://prove2.me/submissions/bf1da95b-079d-4583-b054-d66895a525ff

import Theorems.hex_9d.hex_2d.Thm_Tile_Construction_Probe_Terminal_star_seam_receiver
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Definitions.hex_ad.hex_0e.Def_Tile_Construction_Chain_ProbeTailRouteCore
import Definitions.hex_2f.hex_62.Def_Tile_Construction_Prefix_ProbeTailSpellReflect
import Definitions.hex_f2.hex_63.Def_Tile_Construction_Select_InteriorLift
import Theorems.hex_d2.hex_9d.Thm_Tile_Construction_Probe_Registration_probe_row_cut_disjoint
import Theorems.hex_2b.hex_17.Thm_Tile_Construction_Probe_Registration_probe_forward
import Theorems.hex_02.hex_23.Thm_Tile_Construction_Probe_Registration_probe_input_mem_Blk
import Theorems.hex_66.hex_36.Thm_Tile_Construction_Family_ProbeTailFCombinedTransport_probe_absent
import Theorems.hex_1d.hex_74.Thm_Tile_Construction_Family_FProbe_f_source_ok
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Theorems.hex_74.hex_2e.Thm_Tile_Construction_Family_ProbeTailOwnForeign_foreign_absent
import Theorems.hex_c6.hex_f2.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_base_fibre_mem
import Theorems.hex_97.hex_62.Thm_Tile_Construction_Probe_TailOwnPlatform_recv_z10b
import Theorems.hex_25.hex_60.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_q6e_fibre_mem
import Theorems.hex_90.hex_2b.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_resetTerminal_headIn

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem prun_append (s : PState) (u v : List Bool) :
    prun s (u ++ v) = ((prun s u).1 ++ (prun (prun s u).2 v).1, (prun (prun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, prun, ih]

theorem digit_step : ∀ c seen v : Bool, (c = true ∨ seen = true) →
    prun (pP c seen) (bitSym v) = (bitSym (xor v c), pP (c && !v) true) := by
  decide +kernel

theorem head_step :
    prun pInitial ([true] ++ sepSym false) = ([true] ++ sepSym false, pP true false) := by
  decide +kernel

theorem close_step : ∀ c : Bool,
    prun (pP c true) (sepSym false ++ endSym) = (sepSym false ++ endSym, pDone c) := by
  decide +kernel

theorem digits_run : ∀ (ds : List Bool) (c seen : Bool), (c = true ∨ seen = true) →
    prun (pP c seen) (ds.flatMap bitSym) =
      ((decr c ds).1.flatMap bitSym, pP (decr c ds).2 (seen || !ds.isEmpty)) := by
  intro ds
  induction ds with
  | nil => intro c seen _; simp [prun, decr]
  | cons v ds ih =>
      intro c seen h
      rw [List.flatMap_cons, prun_append, digit_step c seen v h]
      simp only
      rw [ih (c && !v) true (Or.inr rfl)]
      simp [decr]

/-- **One PROBE6 pass on the word layer.**  On the probe word with a nonempty
value field `ds`, the driver writes the probe word of the decremented field and
ends in `pDone` of the final borrow. -/
theorem probe_pass_word (ds : List Bool) (hds : ds ≠ []) :
    prun pInitial (probeWord ds) = (probeWord (decr true ds).1, pDone (decr true ds).2) := by
  have hw : probeWord ds =
      ([true] ++ sepSym false) ++ (ds.flatMap bitSym ++ (sepSym false ++ endSym)) := by
    simp [probeWord]
  have hw' : probeWord (decr true ds).1 =
      ([true] ++ sepSym false) ++ ((decr true ds).1.flatMap bitSym ++
          (sepSym false ++ endSym)) := by
    simp [probeWord]
  rw [hw, hw', prun_append, head_step]
  simp only
  rw [prun_append, digits_run ds true false (Or.inl rfl)]
  simp only
  have hne : (false || !ds.isEmpty) = true := by
    cases ds with
    | nil => exact absurd rfl hds
    | cons _ _ => rfl
  rw [hne, close_step]

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

/-- The decrement with borrow: `val` of the written field plus the borrow-out
times `2 ^ width` equals `val` of the read field minus the borrow-in, plus
`2 ^ width` when it wraps. -/
theorem decr_val : ∀ (c : Bool) (ds : List Bool),
    val (decr c ds).1 + (if c then 1 else 0) =
      val ds + (if (decr c ds).2 then 2 ^ ds.length else 0) := by
  intro c ds
  induction ds generalizing c with
  | nil => cases c <;> simp [decr, val]
  | cons v ds ih =>
      have h := ih (c && !v)
      simp only [decr, val, List.length_cons, pow_succ]
      cases hB : (decr (c && !v) ds).2 <;> simp only [hB] at h ⊢ <;>
        cases c <;> cases v <;> (try simp at h ⊢) <;> omega

/-- A nonzero field is decremented without wrap (key `continue`); the zero
field wraps (key `terminal`). -/
theorem decr_true (ds : List Bool) :
    val (decr true ds).1 + 1 = val ds + (if (decr true ds).2 then 2 ^ ds.length else 0) :=
  by simpa using decr_val true ds

theorem val_lt (ds : List Bool) : val ds < 2 ^ ds.length := by
  induction ds with
  | nil => simp [val]
  | cons v ds ih => cases v <;> simp [val, pow_succ] <;> omega

theorem borrow_iff_zero (ds : List Bool) : (decr true ds).2 = true ↔ val ds = 0 := by
  have h := decr_true ds
  have hl := val_lt (decr true ds).1
  rw [decr_length] at hl
  constructor
  · intro hb; rw [hb] at h; simp at h; omega
  · intro hz
    by_contra hb
    simp only [Bool.not_eq_true] at hb
    rw [hb] at h; simp at h; omega

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

theorem rowWord_val (ds : List Bool) : ∀ k, k ≤ val ds → val (rowWord ds k) = val ds - k := by
  intro k
  induction k with
  | zero => intro _; simp [rowWord]
  | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hne : val (rowWord ds k) ≠ 0 := by omega
      have hb : (decr true (rowWord ds k)).2 = false := by
        cases hbb : (decr true (rowWord ds k)).2
        · rfl
        · exact absurd ((borrow_iff_zero _).1 hbb) hne
      have h := decr_true (rowWord ds k)
      rw [hb] at h
      simp only [rowWord]
      simp at h
      omega

end Tile.Construction.Probe.Word



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translate_zero (p : Position d) : Position.translate 0 p = p := by
  funext i
  simp [Position.translate]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

theorem lastStation_cons (s : D.State) (b b' : Bool) (w : List Bool) :
    D.lastStation s b (b' :: w) = D.lastStation (D.step s b) b' w := rfl

/-- The last station of a row is a station of the row, with the empty suffix. -/
theorem lastStation_mem_stations (s : D.State) (b : Bool) (w : List Bool) :
    ((D.lastStation s b w).1, (D.lastStation s b w).2, ([] : List Bool)) ∈
      D.stations s (b :: w) := by
  induction w generalizing s b with
  | nil => simp
  | cons b' w ih =>
      rw [lastStation_cons, stations_cons]
      exact List.mem_cons_of_mem _ (ih (D.step s b) b')

end Driver

end Tile.Construction.Passes.Driver



end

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

-- source: Tile.Construction.Passes.Declared
section

set_option autoImplicit false

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace Tile.Construction.Passes.Declared

theorem mem_listUnion {α β : Type*} [DecidableEq β] {l : List α} {f : α → Finset β}
    {x : β} : x ∈ listUnion l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [listUnion]
  | cons a l ih =>
      change x ∈ f a ∪ listUnion l f ↔ _
      rw [Finset.mem_union, ih]
      simp

end Tile.Construction.Passes.Declared

open Tile.Construction.Passes.Declared

namespace Tile.Construction.Passes.Driver.Driver

variable {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)

end Tile.Construction.Passes.Driver.Driver

namespace Tile.Construction.Passes.Choice

variable {d : ℕ} {Label : Type} [DecidableEq Label]

section DeclRunPass

variable {S : System d Label}

end DeclRunPass

end Tile.Construction.Passes.Choice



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

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Prefix.ProbeTailRoutePt
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

theorem toward_px (x y z : ℤ) : toward (x, y, z) (x + 1, y, z) = xp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mx (x y z : ℤ) : toward (x, y, z) (x - 1, y, z) = xm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_py (x y z : ℤ) : toward (x, y, z) (x, y + 1, z) = yp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_my (x y z : ℤ) : toward (x, y, z) (x, y - 1, z) = ym := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_pz (x y z : ℤ) : toward (x, y, z) (x, y, z + 1) = zp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mz (x y z : ℤ) : toward (x, y, z) (x, y, z - 1) = zm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

/-- **Back along a unit step is the opposite face.** -/
theorem toward_swap (a b : Pt) (h : UnitStep a b) : toward b a = (toward a b).opposite := by
  obtain ⟨x, y, z⟩ := a
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [toward_px]
    have := toward_mx (x + 1) y z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mx]
    have := toward_px (x - 1) y z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_py]
    have := toward_my x (y + 1) z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_my]
    have := toward_py x (y - 1) z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_pz]
    have := toward_mz x y (z + 1)
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mz]
    have := toward_pz x y (z - 1)
    simp only [sub_add_cancel] at this
    rw [this]; rfl

/-- Neighbours commute with translations. -/
theorem nbr_translate (v q : Position 3) (e : Direction 3) :
    nbr (Position.translate v q) e = Position.translate v (nbr q e) := by
  simp only [nbr, Position.translate]
  funext i
  simp only [Pi.add_apply]
  ring

end Tile.Construction.Prefix.ProbeTailRoutePt



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Prefix.ProbeStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

open Tile.Construction.Prefix.ProbeNativeReturn

open Tile.Construction.Prefix.ProbeGuide

open Tile.Construction.Prefix.ProbeStationShift

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (.guide p (step s b).2 .fork) := by
  simp [forkTile, xm, zp, yp]

end Tile.Construction.Prefix.ProbeStation



end

-- source: Tile.Construction.Prefix.ProbeFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

/-- The typed station stock is exactly the image of source station roles. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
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

end Tile.Construction.Prefix.ProbeFamily



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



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

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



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

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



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

open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRoutePt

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

/-- A passed unit-step check, read at an index. -/
theorem unitChain_get : ∀ (l : List Pt), unitChain l = true →
    ∀ i (h : i + 1 < l.length), UnitStep (l[i]'(by omega)) l[i + 1]
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: rest, hc, i, h => by
      simp only [unitChain, Bool.and_eq_true, decide_eq_true_eq] at hc
      cases i with
      | zero => exact hc.1
      | succ i =>
          have := unitChain_get (b :: rest) hc.2 i (by simp at h ⊢; omega)
          simpa using this

/-- The source polyline of a phase steps by unit vectors, from its producer on. -/
theorem phaseGeom (ph : Phase) : unitChain (producer ph :: points ph) = true := by
  cases ph <;> decide

/-- Consecutive points of a phase are unit steps. -/
theorem unit_next (ph : Phase) (i : ℕ) (h : i + 1 < (points ph).length) :
    UnitStep ((points ph)[i]'(by omega)) ((points ph)[i + 1]) := by
  have := unitChain_get _ (phaseGeom ph) (i + 1) (by simp; omega)
  simpa using this

/-- Each point is a unit step from the point before it. -/
theorem unit_prev (ph : Phase) (i : Fin (points ph).length) :
    UnitStep (prevPt ph i) (points ph)[i.val] := by
  unfold prevPt
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]
    have hlen := phase_length_pos ph
    have := unitChain_get _ (phaseGeom ph) 0 (by simp; omega)
    simpa [h0] using this
  · simp only [h0, ↓reduceDIte]
    have := unit_next ph (i.val - 1) (by omega)
    have he : i.val - 1 + 1 = i.val := by omega
    simp only [he] at this
    exact this

/-- The input face is the opposite of the previous output face. -/
theorem inFace_eq (ph : Phase) (i : Fin (points ph).length) (h : 0 < i.val) :
    inFace ph i = (toward ((points ph)[i.val - 1]'(by omega))
      (points ph)[i.val]).opposite := by
  have hu := unit_prev ph i
  unfold inFace
  unfold prevPt at hu ⊢
  simp only [show i.val ≠ 0 by omega, ↓reduceDIte] at hu ⊢
  exact toward_swap _ _ hu

/-- A face differs from its opposite. -/
theorem ne_opposite (e : Direction 3) : e ≠ e.opposite := by
  intro h
  have := congrArg Direction.sign h
  cases hs : e.sign <;> simp [Direction.opposite, hs, AxisSign.opposite] at this

/-- No serial tile has its input and output on one face (closed check per phase). -/
theorem in_ne_out (ph : Phase) : ∀ i, inFace ph i ≠ outFace ph i := by
  cases ph <;> decide

theorem candR_inPort (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    candR (inPort q ph i) = some (serialTile q ph i) := by
  unfold inPort
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, phase_length_pos ph⟩ := Fin.ext h0
    subst hi
    cases ph <;> rfl
  · simp only [h0, ↓reduceIte, candR]
    rw [dif_pos (by omega)]
    congr 2
    exact Fin.ext (by simp; omega)

/-- A serial tile carries its input port on its input face. -/
theorem serial_in (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i (inFace ph i) = some (inPort q ph i) := by
  rw [serial_eq]
  simp [in_ne_out ph i]

/-- The decoder recognises every input face. -/
theorem DR_in (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    DR (inFace ph i) (inPort q ph i) = some (serialTile q ph i) := by
  unfold DR
  rw [candR_inPort]
  simp [serial_in]

/-- The decoder declines the final output of every phase. -/
theorem DR_final (q : Bool) (ph : Phase) : DR (finalDirection ph) (finalPort q ph) = none := by
  cases ph <;> cases q <;> decide

/-- The decoder declines every nonfinal output face. -/
theorem DR_out (q : Bool) (ph : Phase) (i : Fin (points ph).length)
    (h : i.val + 1 < (points ph).length) :
    DR (outFace ph i) (.edge q ph i.val) = none := by
  simp only [DR, candR, h, ↓reduceDIte]
  rw [if_neg]
  rw [serial_eq]
  have hin : inFace ph ⟨i.val + 1, h⟩ = (outFace ph i).opposite := by
    rw [inFace_eq ph ⟨i.val + 1, h⟩ (by simp)]
    unfold outFace
    simp [h]
  have hne : outFace ph i ≠ inFace ph ⟨i.val + 1, h⟩ := by
    rw [hin]
    exact ne_opposite _
  simp only [hne, ↓reduceIte]
  split_ifs
  · unfold outPort
    split_ifs
    · simp
    · cases ph <;> simp [finalPort]
  · simp

/-- **The reset decoder is consistent on the reset stock.** -/
theorem DR_ok : DecoderOK stockT DR := by
  intro x hx f l hf
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
  cases r with
  | serial q ph i =>
      change serialTile q ph i f = some l at hf
      rw [serial_eq] at hf
      dsimp only at hf
      split_ifs at hf with h1 h2
      · cases hf
        subst h1
        left
        unfold outPort
        by_cases hn : i.val + 1 < (points ph).length
        · simp only [hn, ↓reduceIte]
          exact DR_out q ph i hn
        · simp only [hn, ↓reduceIte]
          have hf : outFace ph i = finalDirection ph := by
            unfold outFace
            simp [hn]
          rw [hf]
          exact DR_final q ph
      · cases hf
        subst h2
        right
        exact DR_in q ph i
  | fork q first =>
      change forkTile q first f = some l at hf
      cases q <;> cases first <;> revert f l hf <;> decide
  | guard =>
      change (none : Option Port) = some l at hf
      cases hf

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

theorem phaseKey_eq (p : Bool) (ph : Phase) (r : List Char) :
    phaseKey (phaseChars p ph ++ r) = phaseIdx ph := by
  cases ph <;> cases p <;> rfl

/-- A reset phase stem followed by a comma determines phase, parity and remainder. -/
theorem phase_sep {p p' : Bool} {ph ph' : Phase} {r r' : List Char}
    (h : phaseChars p ph ++ ',' :: r = phaseChars p' ph' ++ ',' :: r') :
    p = p' ∧ ph = ph' ∧ r = r' := by
  have hk := congrArg phaseKey h
  rw [phaseKey_eq, phaseKey_eq] at hk
  cases ph <;> cases ph' <;> simp [phaseIdx] at hk
  all_goals
    dsimp only [phaseChars] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at h
    obtain ⟨hp, h⟩ := parity_sep h
    exact ⟨hp, rfl, by simpa only [List.cons.injEq, true_and] using h⟩

theorem portKey_eq (l : Port) : portKey (portChars l) = portIdx l := by
  cases l with
  | continueIn p => cases p <;> rfl
  | terminalIn p => cases p <;> rfl
  | _ => rfl

/-- The reset character grammar is injective for every natural edge index. -/
theorem portChars_inj (l l' : Port) (h : portChars l = portChars l') : l = l' := by
  have hk := congrArg portKey h
  rw [portKey_eq, portKey_eq] at hk
  cases l with
  | edge p ph i =>
      cases l' <;> simp [portIdx] at hk
      rename_i p' ph' i'
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      obtain ⟨hp, hph, h⟩ := phase_sep h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      subst hp hph hi
      rfl
  | continueIn p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.continueIn (parity_sep h).1
  | terminalIn p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.terminalIn (parity_sep h).1
  | tailFork p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.tailFork (parity_sep h).1
  | lower p first =>
      cases l' <;> simp [portIdx] at hk
      rename_i p' first'
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      obtain ⟨hp, hrest⟩ := parity_sep h
      clear h
      subst hp
      have hf : first = first' := by
        cases first <;> cases first'
        · rfl
        · exact absurd (List.cons.inj hrest).1 (by decide)
        · exact absurd (List.cons.inj hrest).1 (by decide)
        · rfl
      subst hf
      rfl
  | westIn p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.westIn (parity_sep h).1
  | arrive p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.arrive (parity_sep h).1
  | upper p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.upper (parity_sep h).1
  | launch p =>
      cases l' <;> simp [portIdx] at hk
      rename_i p'
      change labelChars (.north (.lo (!p) .head 3)) =
        labelChars (.north (.lo (!p') .head 3)) at h
      have hl := Tile.Construction.Prefix.ProbeTailSpellReflect.labelChars_inj _ _ h
      have hp : Bool.not p = Bool.not p' := by
        injection hl with hport
        injection hport with hp
      have hp' : p = p' := by simpa using congrArg Bool.not hp
      exact congrArg Port.launch hp'
  | r2 =>
      cases l' <;> simp [portIdx] at hk
      rfl

/-- Equal reset source spellings determine exactly the same typed port. This
supplies queried-label reflection for every retained reset face. -/
theorem spell_injective : Function.Injective spell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [spell_eq l, spell_eq l', String.toList_ofList, String.toList_ofList] at h2
  exact portChars_inj l l' h2

end Tile.Construction.Probe.TailSpellReflectReset



end

-- source: Tile.Construction.FrameZero.ProbeSemantics
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeSemantics

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

open Tile.Construction.FrameZero.Probe

@[simp] theorem stationTile_finalFork (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Prefix.ProbeFamily.stationTile ⟨(p, s, b), finalForkIndex p s b⟩ =
      forkTile p s b := by
  simp [Tile.Construction.Prefix.ProbeFamily.stationTile, finalForkIndex, stationPiece,
    stationPrefix, List.getElem_append_right]

/-- The source reset key records terminal completion exactly. -/
@[simp] theorem resetKey_eq_terminalKey_iff (s : State) :
    resetKey s = .terminalKey ↔ s = .done true := by
  cases s <;> simp [resetKey]
  case done b => cases b <;> simp [resetKey]

/-- The final decision fork's race-facing port carries the source reset key. -/
theorem fork_reset_port (p : Parity) (s : State) (b : Bool) :
    forkTile p s b yp = some (.resetStart p (resetKey (step s b).2)) := by
  simp [forkTile, xm, zp, yp]

/-- Reading a literal prefix never evaluates the symbolic suffix. -/
theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

/-- A fixed character mismatch refutes `startsWith` without reducing either
suffix. -/
theorem startsWith_false_of_char_mismatch
    (text pat : String) (k : Nat) (a b : Char)
    (hpat : pat.toList[k]? = some a)
    (htext : text.toList[k]? = some b)
    (hne : a ≠ b) :
    text.startsWith pat = false := by
  cases h : text.startsWith pat with
  | false => rfl
  | true =>
      have hp : pat.toList <+: text.toList :=
        String.startsWith_string_iff.mp h
      obtain ⟨tail, htail⟩ := hp
      have hk : k < pat.toList.length :=
        (List.getElem?_eq_some_iff.mp hpat).1
      have hget : text.toList[k]? = pat.toList[k]? := by
        rw [← htail, List.getElem?_append_left hk]
      have hab : some b = some a :=
        htext.symm.trans (hget.trans hpat)
      exact (hne (Option.some.inj hab).symm).elim

/-- A literal head is a prefix of itself followed by an opaque suffix. -/
theorem startsWith_append_self (pre tail : String) :
    (pre ++ tail).startsWith pre = true := by
  apply String.startsWith_string_iff.mpr
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem northBase_char7 (raw : String) :
    (northBase raw).toList[7]? = some 'n' := by
  change
    (("c43-r1-north[north17[base," ++ raw) ++ "]]").toList[7]? =
      some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

theorem northBridge_char7
    (tr : Tile.Construction.Prefix.ProbeReader.Transition)
    (number : Fin 2) (outgoing : Bool) :
    (northPortSpell (.bridge tr number outgoing)).toList[7]? = some 'n' := by
  change
    ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
      toString number.val ++ "," ++ (if outgoing then "out" else "in") ++
      "]]").toList[7]? = some 'n'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-north[north17[bridge," _ (by decide)]
  decide

theorem northPortSpell_char7 :
    ∀ n : NorthPort, (northPortSpell n).toList[7]? = some 'n'
  | .lo p s level => northBase_char7 _
  | .ln p s edge => northBase_char7 _
  | .bi p s => northBase_char7 _
  | .cp p s => northBase_char7 _
  | .branch p s b => northBase_char7 _
  | .q p s b => northBase_char7 _
  | .d p s b => northBase_char7 _
  | .sa p s b => northBase_char7 _
  | .store tr edge => northBase_char7 _
  | .northPath tr edge => northBase_char7 _
  | .evenJog tr edge => northBase_char7 _
  | .evenDrop tr edge => northBase_char7 _
  | .oddRepair tr edge => northBase_char7 _
  | .returnPath tr edge => northBase_char7 _
  | .bridge tr number outgoing => northBridge_char7 tr number outgoing

theorem guideEntrance_char13 (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).toList[13]? = some 'i' := by
  change
    ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[13]? = some 'i'
  simp only [String.append_assoc]
  rw [prefix_char 13 "c43-r1-guide-in[" _ (by decide)]
  decide

theorem guideEntrance_char7 (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).toList[7]? = some 'g' := by
  change
    ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[7]? = some 'g'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-guide-in[" _ (by decide)]
  decide

theorem guideEdge_char7
    (p : Parity) (s : State) (i : Fin 62) :
    (guidePortSpell p s (.edge i)).toList[7]? = some 'e' := by
  change
    ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
      toString i.val ++ "]").toList[7]? = some 'e'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-edge[guide," _ (by decide)]
  decide

theorem guideFork_char7 (p : Parity) (s : State) :
    (guidePortSpell p s .fork).toList[7]? = some 'g' := by
  change
    ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[7]? = some 'g'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-guide-fork[" _ (by decide)]
  decide

theorem northPortSpell_not_fork (n : NorthPort) :
    (northPortSpell n).startsWith "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (northPortSpell n) "c43-r1-guide-fork[" 7 'g' 'n'
    (by decide) (northPortSpell_char7 n) (by decide)

theorem northPortSpell_not_reset (n : NorthPort) :
    (northPortSpell n).startsWith "c43-r1-reset-start[" = false :=
  startsWith_false_of_char_mismatch
    (northPortSpell n) "c43-r1-reset-start[" 7 'r' 'n'
    (by decide) (northPortSpell_char7 n) (by decide)

theorem guideEntrance_not_fork (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).startsWith
      "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (guidePortSpell p s .entrance) "c43-r1-guide-fork[" 13 'f' 'i'
    (by decide) (guideEntrance_char13 p s) (by decide)

theorem guideEdge_not_fork
    (p : Parity) (s : State) (i : Fin 62) :
    (guidePortSpell p s (.edge i)).startsWith
      "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (guidePortSpell p s (.edge i)) "c43-r1-guide-fork[" 7 'g' 'e'
    (by decide) (guideEdge_char7 p s i) (by decide)

theorem guideFork_startsWith (p : Parity) (s : State) :
    (guidePortSpell p s .fork).startsWith
      "c43-r1-guide-fork[" = true := by
  change
    ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").startsWith
        "c43-r1-guide-fork[" = true
  simp only [String.append_assoc]
  exact startsWith_append_self _ _

theorem guidePortSpell_not_reset
    (p : Parity) (s : State) (g : GuidePort) :
    (guidePortSpell p s g).startsWith "c43-r1-reset-start[" = false := by
  cases g with
  | entrance =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s .entrance) "c43-r1-reset-start[" 7 'r' 'g'
        (by decide) (guideEntrance_char7 p s) (by decide)
  | edge i =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s (.edge i)) "c43-r1-reset-start[" 7 'r' 'e'
        (by decide) (guideEdge_char7 p s i) (by decide)
  | fork =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s .fork) "c43-r1-reset-start[" 7 'r' 'g'
        (by decide) (guideFork_char7 p s) (by decide)

theorem resetStart_char7 (p : Parity) (k : ResetKey) :
    (labelSpell (.resetStart p k)).toList[7]? = some 'r' := by
  change
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell k ++ "]").toList[7]? =
      some 'r'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-reset-start[" _ (by decide)]
  decide

theorem resetStart_not_fork (p : Parity) (k : ResetKey) :
    forkPrefix (some (.resetStart p k)) = false := by
  change (labelSpell (.resetStart p k)).startsWith "c43-r1-guide-fork[" = false
  exact startsWith_false_of_char_mismatch
    (labelSpell (.resetStart p k)) "c43-r1-guide-fork[" 7 'g' 'r'
    (by decide) (resetStart_char7 p k) (by decide)

theorem forkPrefix_iff (o : Option Label) :
    forkPrefix o = true ↔ ∃ p s, o = some (.guide p s .fork) := by
  cases o with
  | none => simp [forkPrefix]
  | some l =>
    cases l with
    | north n =>
      have hfalse : forkPrefix (some (.north n)) = false := by
        change
          (northPortSpell n).startsWith "c43-r1-guide-fork[" = false
        exact northPortSpell_not_fork n
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p, s, h⟩
        have h' : (.north n : Label) = .guide p s .fork :=
          Option.some.inj h
        cases h'
    | guide p s g =>
      cases g with
      | entrance =>
          have hfalse :
              forkPrefix (some (.guide p s .entrance)) = false := by
            change
              (guidePortSpell p s .entrance).startsWith
                "c43-r1-guide-fork[" = false
            exact guideEntrance_not_fork p s
          rw [hfalse]
          constructor
          · intro h
            cases h
          · rintro ⟨p', s', h⟩
            have h' : (.guide p s .entrance : Label) =
                .guide p' s' .fork := Option.some.inj h
            injection h' with hp hs hg
            cases hg
      | edge i =>
          have hfalse :
              forkPrefix (some (.guide p s (.edge i))) = false := by
            change
              (guidePortSpell p s (.edge i)).startsWith
                "c43-r1-guide-fork[" = false
            exact guideEdge_not_fork p s i
          rw [hfalse]
          constructor
          · intro h
            cases h
          · rintro ⟨p', s', h⟩
            have h' : (.guide p s (.edge i) : Label) =
                .guide p' s' .fork := Option.some.inj h
            injection h' with hp hs hg
            cases hg
      | fork =>
          constructor
          · intro _
            exact ⟨p, s, rfl⟩
          · intro _
            change
              (guidePortSpell p s .fork).startsWith
                "c43-r1-guide-fork[" = true
            exact guideFork_startsWith p s
    | resetStart p k =>
      rw [resetStart_not_fork p k]
      constructor
      · intro h
        cases h
      · rintro ⟨p', s', h⟩
        have h' : (.resetStart p k : Label) = .guide p' s' .fork :=
          Option.some.inj h
        cases h'

theorem bitsCode_no_l (w : List Bool) :
    'l' ∉ (Tile.Construction.Prefix.State.bitsCode w).toList := by
  induction w with
  | nil => simp [Tile.Construction.Prefix.State.bitsCode]
  | cons b w ih => cases b <;> simp [Tile.Construction.Prefix.State.bitsCode, String.toList_append,
      ih]

theorem sourceName_no_l (s : State) : 'l' ∉ (sourceName s).toList := by
  have append_no_l (a b : String) (ha : 'l' ∉ a.toList) (hb : 'l' ∉ b.toList) :
      'l' ∉ (a ++ b).toList := by
    intro h
    have h' : 'l' ∈ a.toList ++ b.toList := by
      simpa only [String.toList_append] using h
    rcases List.mem_append.mp h' with h' | h'
    · exact ha h'
    · exact hb h'
  cases s with
  | head => decide
  | bad => decide
  | start p =>
      exact append_no_l "PROBE6.S.b1.seen0.p" (Tile.Construction.Prefix.State.bitsCode p.1)
        (by decide) (bitsCode_no_l p.1)
  | digits0 p =>
      exact append_no_l "PROBE6.P.b1.seen0.p" (Tile.Construction.Prefix.State.bitsCode p.1)
        (by decide) (bitsCode_no_l p.1)
  | digits1 borrow p =>
      cases borrow <;>
        exact append_no_l _ (Tile.Construction.Prefix.State.bitsCode p.1)
          (by decide) (bitsCode_no_l p.1)
  | ending borrow p =>
      cases borrow <;>
        exact append_no_l _ (Tile.Construction.Prefix.State.bitsCode p.1)
          (by decide) (bitsCode_no_l p.1)
  | done borrow => cases borrow <;> decide

theorem string_endsWith_iff (s q : String) :
    s.endsWith q = true ↔ q.toList <:+ s.toList := by
  rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
  simp

theorem endsWith_append_self (pre tail : String) :
    (pre ++ tail).endsWith tail = true := by
  apply (string_endsWith_iff _ _).mpr
  rw [String.toList_append]
  exact List.suffix_append _ _

theorem endsWith_false_of_no_l (text : String)
    (hn : 'l' ∉ text.toList) :
    text.endsWith ",terminal]" = false := by
  cases h : text.endsWith ",terminal]" with
  | false => rfl
  | true =>
      have hs := (string_endsWith_iff text ",terminal]").mp h
      have hm : 'l' ∈ ",terminal]".toList := by decide
      exact (hn (hs.subset hm)).elim

theorem resetStart_continue_no_l (p : Parity) :
    'l' ∉ (labelSpell (.resetStart p .continueKey)).toList := by
  change 'l' ∉
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "continue" ++ "]").toList
  simp only [String.toList_append, List.mem_append, not_or]
  refine ⟨⟨⟨⟨(by decide), ?_⟩, (by decide)⟩, (by decide)⟩, (by decide)⟩
  cases p <;> decide

theorem resetStart_terminal_true (p : Parity) :
    terminalPort (some (.resetStart p .terminalKey)) = true := by
  have hpre :
      (labelSpell (.resetStart p .terminalKey)).startsWith
        "c43-r1-reset-start[" = true := by
    change
      ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "terminal" ++ "]").startsWith
        "c43-r1-reset-start[" = true
    simp only [String.append_assoc]
    exact startsWith_append_self _ _
  have hsuff :
      (labelSpell (.resetStart p .terminalKey)).endsWith ",terminal]" = true := by
    change
      ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "terminal" ++ "]").endsWith
        ",terminal]" = true
    have hlit : "," ++ ("terminal" ++ "]") = ",terminal]" := by decide
    calc
      _ = (("c43-r1-reset-start[" ++ paritySpell p) ++ ",terminal]").endsWith
          ",terminal]" := by
        simp only [String.append_assoc, hlit]
      _ = true := endsWith_append_self _ _
  change
    ((labelSpell (.resetStart p .terminalKey)).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p .terminalKey)).endsWith ",terminal]") = true
  rw [hpre, hsuff]
  rfl

theorem resetStart_continue_false (p : Parity) :
    terminalPort (some (.resetStart p .continueKey)) = false := by
  change
    ((labelSpell (.resetStart p .continueKey)).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p .continueKey)).endsWith ",terminal]") = false
  rw [endsWith_false_of_no_l _ (resetStart_continue_no_l p)]
  exact Bool.and_false _

theorem append_no_l (a b : String)
    (ha : 'l' ∉ a.toList) (hb : 'l' ∉ b.toList) :
    'l' ∉ (a ++ b).toList := by
  intro h
  have h' : 'l' ∈ a.toList ++ b.toList := by
    simpa only [String.toList_append] using h
  rcases List.mem_append.mp h' with h' | h'
  · exact ha h'
  · exact hb h'

theorem resetStart_dormant_no_l (p : Parity) (s : State) :
    'l' ∉ (labelSpell (.resetStart p (.dormant s))).toList := by
  have hp : 'l' ∉ (paritySpell p).toList := by
    cases p <;> decide
  have hhead : 'l' ∉ ("c43-r1-reset-start[" ++ paritySpell p).toList :=
    append_no_l _ _ (by decide) hp
  have hcomma : 'l' ∉
      (("c43-r1-reset-start[" ++ paritySpell p) ++ ",").toList :=
    append_no_l _ _ hhead (by decide)
  have hkey : 'l' ∉ ("dormant-" ++ sourceName s).toList :=
    append_no_l _ _ (by decide) (sourceName_no_l s)
  change 'l' ∉
    (((("c43-r1-reset-start[" ++ paritySpell p) ++ ",") ++
      ("dormant-" ++ sourceName s)) ++ "]").toList
  exact append_no_l _ _ (append_no_l _ _ hcomma hkey) (by decide)

theorem resetStart_dormant_false (p : Parity) (s : State) :
    terminalPort (some (.resetStart p (.dormant s))) = false := by
  change
    ((labelSpell (.resetStart p (.dormant s))).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p (.dormant s))).endsWith ",terminal]") = false
  rw [endsWith_false_of_no_l _ (resetStart_dormant_no_l p s)]
  exact Bool.and_false _

theorem terminalPort_iff (o : Option Label) :
    terminalPort o = true ↔ ∃ p, o = some (.resetStart p .terminalKey) := by
  cases o with
  | none => simp [terminalPort]
  | some l =>
    cases l with
    | north n =>
      have hfalse : terminalPort (some (.north n)) = false := by
        change
          ((northPortSpell n).startsWith "c43-r1-reset-start[" &&
            (northPortSpell n).endsWith ",terminal]") = false
        rw [northPortSpell_not_reset n]
        rfl
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p, h⟩
        have h' : (.north n : Label) =
            .resetStart p .terminalKey := Option.some.inj h
        cases h'
    | guide p s g =>
      have hfalse : terminalPort (some (.guide p s g)) = false := by
        change
          ((guidePortSpell p s g).startsWith "c43-r1-reset-start[" &&
            (guidePortSpell p s g).endsWith ",terminal]") = false
        rw [guidePortSpell_not_reset p s g]
        rfl
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p', h⟩
        have h' : (.guide p s g : Label) =
            .resetStart p' .terminalKey := Option.some.inj h
        cases h'
    | resetStart p k =>
      cases k with
      | terminalKey =>
        rw [resetStart_terminal_true p]
        constructor
        · intro _
          exact ⟨p, rfl⟩
        · intro _
          rfl
      | continueKey =>
        rw [resetStart_continue_false p]
        constructor
        · intro h
          cases h
        · rintro ⟨p', h⟩
          have h' : (.resetStart p .continueKey : Label) =
              .resetStart p' .terminalKey := Option.some.inj h
          cases h'
      | dormant s =>
        rw [resetStart_dormant_false p s]
        constructor
        · intro h
          cases h
        · rintro ⟨p', h⟩
          have h' : (.resetStart p (.dormant s) : Label) =
              .resetStart p' .terminalKey := Option.some.inj h
          cases h'

/-- On typed PROBE labels the String detector recognizes exactly guide-fork and
terminal-reset faces. This is a label grammar theorem, with no stock enumeration. -/
theorem terminalFork_physicalSpell_iff (t : PhysicalTile 3 Label) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell t) = true ↔
      (∃ p s, t xm = some (.guide p s .fork)) ∧
      (∃ p, t yp = some (.resetStart p .terminalKey)) := by
  have heq : Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell t) =
      (forkPrefix (t xm) && terminalPort (t yp)) := by
    cases hx : t xm <;> cases hy : t yp <;>
      simp only [Tile.Construction.Prefix.InventoryRepair.terminalFork, physicalSpell, hx, hy,
          Option.map_none,
        Option.map_some, forkPrefix, terminalPort] <;> rfl
  rw [heq, Bool.and_eq_true, forkPrefix_iff, terminalPort_iff]

/-- A decision fork is selected precisely when its transition completes with borrow. -/
theorem terminalFork_finalFork_iff (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell (forkTile p s b)) = true ↔
      (step s b).2 = .done true := by
  rw [terminalFork_physicalSpell_iff]
  simp [fork_guide_bond, fork_reset_port]

open Tile.Construction.Prefix.ProbeStore Tile.Construction.Prefix.ProbeNativeReturn

open Tile.Construction.Prefix.ProbeStationShift

theorem noReset_tile2 (d₁ d₂ : Direction 3) (n₁ n₂ : NorthPort) :
    NoReset (tile2 d₁ (.north n₁) d₂ (.north n₂)) := by
  intro e p k
  simp only [tile2]
  split_ifs <;> simp

theorem noReset_reader (p : Parity) (s : State) (b : Bool)
    (r : ReaderRole) : NoReset (rawTile p s b r) := by
  intro e p' k
  cases r <;> simp only [rawTile] <;> split_ifs <;> simp

theorem noReset_return (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : NoReset (returnTile p s b i) := by
  intro e p' k
  simp only [returnTile]
  split_ifs <;> simp

theorem noReset_shiftedReturn (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : NoReset (shiftedReturnTile p s b i) := by
  intro e p' k
  simp only [shiftedReturnTile]
  split_ifs <;> simp [noReset_return p s b i e p' k]

theorem noReset_shiftedStore (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReset t) :
    NoReset (shiftedStoreTile p s b q t) := by
  intro e p' k
  simp only [shiftedStoreTile]
  split_ifs <;> simp [ht e p' k]

theorem noReset_nativeLo (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReset t) :
    NoReset (nativeLoTile p s b q t) := by
  intro e p' k
  simp only [nativeLoTile]
  split_ifs <;> simp [ht e p' k]

theorem noReset_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoReset x.2 := by
  cases p <;>
    simp [rawStorePiece, startTile, startSecondTile, bridgeStartTile,
      northCornerTile, northRunTile, evenTerminal, oddTerminal, noReset_tile2] <;>
    aesop (add safe apply noReset_tile2)

theorem noReset_shiftedStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedStorePiece p s b, NoReset x.2 := by
  intro x hx
  simp only [shiftedStorePiece, List.mem_flatMap] at hx
  obtain ⟨⟨q,t⟩, ht, hx⟩ := hx
  have hclean := noReset_shiftedStore p s b q t (noReset_rawStorePiece p s b _ ht)
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact noReset_tile2 _ _ _ _
    · exact hclean
  · subst x; exact hclean

theorem noReset_shiftedReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedReturnPiece p s b, NoReset x.2 := by
  intro x hx
  simp only [shiftedReturnPiece, List.mem_flatMap] at hx
  obtain ⟨i, _, hx⟩ := hx
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact noReset_shiftedReturn p s b i
    · exact noReset_tile2 _ _ _ _
  · subst x; exact noReset_shiftedReturn p s b i

theorem noReset_shiftedLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedLoTail p s b, NoReset x.2 := by
  cases p <;> simp [shiftedLoTail, evenLoTail, oddLoTail, noReset_tile2]

/-- Before the final singleton, source roles expose only north/guide labels;
in particular, they cannot carry any typed reset port on the race face. -/
theorem stationPrefix_yp_ne_resetStart (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ stationPrefix p s b)
    (p' : Parity) (k : ResetKey) : x.2 yp ≠ some (.resetStart p' k) := by
  simp only [stationPrefix, nativePiece, List.mem_append] at hx
  rcases hx with (((hr | hs) | hret) | hlo) | hg
  · simp only [readerPiece, List.mem_map] at hr
    obtain ⟨r, _, rfl⟩ := hr
    exact noReset_reader p s b r yp p' k
  · exact noReset_shiftedStorePiece p s b x hs yp p' k
  · exact noReset_shiftedReturnPiece p s b x hret yp p' k
  · simp only [List.mem_map] at hlo
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := hlo
    exact noReset_nativeLo p s b q t (noReset_shiftedLoTail p s b _ ht) yp p' k
  · simp only [Tile.Construction.Prefix.ProbeGuide.guidePiece, List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    simp only [Tile.Construction.Prefix.ProbeGuide.guideTile]
    split_ifs <;> simp

end Tile.Construction.FrameZero.ProbeSemantics



end

-- source: Tile.Construction.Prefix.ProbeTailRouteProbeGeom
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt Tile.Construction.Probe.TailRouteReset

open Tile.Construction.Prefix.ProbeNativeReturn (Pt toward returnPoints returnPoint predecessor successor)

open Tile.Construction.Prefix.ProbeStore (sourceStoreY)

open Tile.Construction.Prefix.ProbeStationShift (northShift crossesDown crossesIn)

open Tile.Construction.Prefix.ProbeGuide (guidePoints thisPoint prevPoint nextPoint sourcePoint)

/-- **The next return tile receives on the opposite face.** -/
theorem ret_in_succ' (p w : Bool) :
    ∀ i, i < rlen p w - 1 → rin p w (i + 1) = (rout p w i).opposite := by
  cases p <;> cases w <;> decide

theorem ret_in_succ (p w : Bool) (i : ℕ) (h : i + 1 < rlen p w) :
    rin p w (i + 1) = (rout p w i).opposite :=
  ret_in_succ' p w i (by omega)

theorem rin_zero (p w : Bool) : rin p w 0 = xm := by
  cases p <;> cases w <;> decide

theorem rout_last (p w : Bool) : rout p w (rlen p w - 1) = xp := by
  cases p <;> cases w <;> decide

theorem guide_in_ne_out : ∀ i : Fin 63, gin i ≠ gout i := by decide

theorem guide_in_succ : ∀ i : Fin 63, ∀ h : i.val + 1 < 63,
    gin ⟨i.val + 1, h⟩ = (gout i).opposite := by decide

theorem gin_zero : gin 0 = xm := by decide

theorem gout_last : gout 62 = xp := by decide

theorem guide_last : thisPoint 62 = (30, 1, 0) := by decide

end Tile.Construction.Prefix.ProbeTailRouteProbeGeom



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

-- source: Tile.Construction.Probe.ForkIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Probe.P5StructuralForkIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

open Tile.Construction.FrameZero.ProbeSemantics

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The terminal successor determines all six source faces, independently
of the predecessor state or input bit. -/
theorem terminal_fork_physical (p : Parity) (s : State) (b : Bool)
    (hn : (step s b).2 = .done true) :
    physicalSpell (forkTile p s b) = sourceFork p := by
  unfold physicalSpell forkTile
  rw [hn]
  cases p <;> funext d
  all_goals
    rcases d with ⟨k, sign⟩
    fin_cases k <;> cases sign <;> rfl

end Tile.Construction.Probe.P5StructuralForkIdentity



end

-- source: Tile.Construction.Probe.TailRouteProbeDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteReset (ne_opposite)

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

theorem spec_tile2 {d₁ d₂ : Direction 3} {g₁ g₂ : Label} (hne : d₁ ≠ d₂)
    (hin : rcv g₁ = some (tile2 d₁ g₁ d₂ g₂)) (hf : rface g₁ = d₁)
    (hout : rface g₂ ≠ d₂ ∨ rcv g₂ = none) : Spec (tile2 d₁ g₁ d₂ g₂) := by
  intro f l h
  simp only [tile2] at h
  by_cases h1 : f = d₁
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    right
    simp [D, hf, hin]
  · by_cases h2 : f = d₂
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      left
      rcases hout with h | h
      · simp [D, Ne.symm h]
      · simp [D, h]
    · simp [h1, h2] at h

theorem spec_tile3 {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : Label} (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃)
    (hin : rcv g₁ = some (tile3 d₁ g₁ d₂ g₂ d₃ g₃)) (hf : rface g₁ = d₁)
    (hout2 : rface g₂ ≠ d₂ ∨ rcv g₂ = none) (hout3 : rface g₃ ≠ d₃ ∨ rcv g₃ = none) :
    Spec (tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro f l h
  simp only [tile3] at h
  by_cases h1 : f = d₁
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    right
    simp [D, hf, hin]
  · by_cases h2 : f = d₂
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      left
      rcases hout2 with h | h
      · simp [D, Ne.symm h]
      · simp [D, h]
    · by_cases h3 : f = d₃
      · subst h3
        simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        left
        rcases hout3 with h | h
        · simp [D, Ne.symm h]
        · simp [D, h]
      · simp [h1, h2, h3] at h

section Reader

variable (p : Parity) (s : State) (b : Bool)

theorem spec_lu : Spec (rawTile p s b .lu) := by
  show Spec (tile2 zm _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_ln : Spec (rawTile p s b .ln) := by
  show Spec (tile2 xm _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_pb : Spec (rawTile p s b .pb) := by
  show Spec (tile2 xm _ zm _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_bl : Spec (rawTile p s b .bl) := by
  show Spec (tile2 zp _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_en : Spec (rawTile p s b .en) := by
  show Spec (tile3 xm _ ym _ yp _)
  exact spec_tile3 (by decide) (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    (Or.inl (by simp [rface]; decide))

theorem spec_branch : Spec (rawTile p s b .branch) := by
  show Spec (tile2 (if b then ym else yp) _ xm _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_branchBack : Spec (rawTile p s b .branchBack) := by
  show Spec (tile2 xp _ (if b then yp else ym) _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl
    (Or.inl (by cases b <;> simp [rface] <;> decide))

theorem spec_branchLow : Spec (rawTile p s b .branchLow) := by
  show Spec (tile2 (if b then ym else yp) _ xm _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_reader (q : Position 3) (x : T3) (h : (q, x) ∈ readerPiece p s b) : Spec x := by
  simp only [readerPiece, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩
  · exact spec_lu p s b
  · exact spec_ln p s b
  · exact spec_pb p s b
  · exact spec_bl p s b
  · exact spec_en p s b
  · exact spec_branch p s b
  · exact spec_branchBack p s b
  · exact spec_branchLow p s b

end Reader

section Store

variable (p : Parity) (s : State) (b : Bool)

theorem spec_start : Spec (startTile p s b) := by
  cases p
  · show Spec (tile2 xp _ zp _)
    exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
  · show Spec (tile2 xp _ xm _)
    exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_startSecond : Spec (startSecondTile p s b) := by
  show Spec (tile2 xp _ zp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_bridgeStart : Spec (bridgeStartTile p s b) := by
  show Spec (tile2 zm _ zp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_corner : Spec (northCornerTile p s b) := by
  show Spec (tile2 zm _ yp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_run (i : ℕ) (hi : i < kOf (transition p s b)) : Spec (runNF (transition p s b) i) := by
  unfold runNF
  refine spec_tile2 (by decide) ?_ rfl (Or.inl ?_)
  · simp only [rcv, hi, ↓reduceIte]
    rfl
  · split_ifs <;> simp [rface] <;> decide

theorem spec_bridge0 : Spec (bridge0NF (transition p s b)) :=
  spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_term : Spec (termNF (transition p s b)) := by
  unfold termNF
  cases p
  · exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
  · exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

end Store

section Return

variable (p : Parity) (s : State) (b : Bool)

theorem rface_ret (tr : Transition) (j : ℕ) :
    rface (.north (.returnPath tr j)) = rin tr.parity (wOf tr) j := rfl

theorem rface_bridge1 (tr : Transition) (o : Bool) : rface (.north (.bridge tr 1 o)) = yp := rfl

theorem rface_lo0 (p : Parity) (q : State) : rface (.north (.lo p q 0)) = xm := rfl

theorem rcv_ret (tr : Transition) (j : ℕ) (h : j < rlen tr.parity (wOf tr)) :
    rcv (.north (.returnPath tr j)) = some (retNF tr j) := by
  simp [rcv, h]

theorem spec_ret (i : ℕ) (hi : i < rlen p (step s b).1)
    (hcin : i ≠ cDown p (step s b).1 + 1) : Spec (retNF (transition p s b) i) := by
  have hio := ret_in_ne_out p (step s b).1 i hi
  rw [retNF_tr]
  simp only [hcin, ↓reduceIte]
  refine spec_tile2 hio ?_ rfl (Or.inl ?_)
  · rw [rcv_ret _ _ hi, retNF_tr]
    simp only [hcin, ↓reduceIte]
  · split_ifs with h1 h2
    · rw [rface_bridge1, h1, rout_cDown]
      decide
    · rw [rface_ret]
      exact (show rin p (step s b).1 (i + 1) ≠ rout p (step s b).1 i by
        rw [ret_in_succ p _ i h2]; exact (ne_opposite _).symm)
    · rw [rface_lo0]
      have : i = rlen p (step s b).1 - 1 := by omega
      rw [this, rout_last]
      decide

theorem spec_ret_in (hcin : cDown p (step s b).1 + 1 < rlen p (step s b).1) :
    Spec (retNF (transition p s b) (cDown p (step s b).1 + 1)) := by
  have hio := ret_in_ne_out p (step s b).1 _ hcin
  have hc : ¬ (cDown p (step s b).1 + 1 = cDown p (step s b).1) := by omega
  rw [retNF_tr]
  simp only [hc, ↓reduceIte]
  refine spec_tile2 hio ?_ ?_ (Or.inl ?_)
  · show some (retNF (transition p s b) (cDown p (step s b).1 + 1)) = _
    rw [retNF_tr]
    simp only [hc, ↓reduceIte]
  · rw [rface_bridge1, rin_cIn]
  · split_ifs with h2
    · rw [rface_ret]
      exact (show rin p (step s b).1 (cDown p (step s b).1 + 1 + 1) ≠
          rout p (step s b).1 (cDown p (step s b).1 + 1) by
        rw [ret_in_succ p _ _ h2]; exact (ne_opposite _).symm)
    · exfalso
      have := cDown_lt p (step s b).1
      omega

theorem spec_bridge1 : Spec (bridge1NF (transition p s b)) := by
  refine spec_tile2 (by decide) rfl rfl (Or.inl ?_)
  rw [rface_bridge1]
  decide

end Return

theorem spec_lo (p : Parity) (q : State) (k : ℕ) (hk : k < 3) : Spec (loNF p q k) := by
  unfold loNF
  refine spec_tile2 (by decide) ?_ ?_ (Or.inl ?_)
  · simp [rcv, hk, loNF]
  · simp only [rface]
    have : k ≠ 3 := by omega
    simp [this]
  · split_ifs with h
    · simp [rface]; decide
    · simp only [rface]
      split_ifs <;> decide

theorem guide_eq (p : Parity) (n : State) (i : Fin 63) :
    guideTile p n i = tile2 (gin i) (.guide p n (incoming i)) (gout i) (.guide p n (outgoing i)) :=
  rfl

theorem spec_guide (p : Parity) (n : State) (i : Fin 63) : Spec (guideTile p n i) := by
  rw [guide_eq]
  refine spec_tile2 (guide_in_ne_out i) ?_ ?_ (Or.inl ?_)
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      rfl
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      have hinc : incoming i = .edge ⟨i.val - 1, by omega⟩ := by simp [incoming, h0]
      rw [hinc]
      show some (guideTile p n ⟨i.val - 1 + 1, _⟩) = _
      rw [hi, guide_eq, hinc]
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      exact gin_zero.symm
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      simp only [incoming, h0, ↓reduceIte]
      show gin ⟨i.val - 1 + 1, _⟩ = gin i
      rw [hi]
  · by_cases hl : i.val + 1 < 63
    · simp only [outgoing, hl, ↓reduceDIte, rface]
      exact (show gin ⟨i.val + 1, hl⟩ ≠ gout i by
        rw [guide_in_succ i hl]; exact (ne_opposite _).symm)
    · have : i = 62 := Fin.ext (by have := i.isLt; omega)
      subst this
      show xm ≠ gout 62
      rw [gout_last]
      decide

theorem spec_fork (p : Parity) (n : State) : Spec (forkT p n) :=
  spec_tile3 (by decide) (by decide) rfl rfl (Or.inl (by simp [rface]; decide)) (Or.inr rfl)

section Station

variable (p : Parity) (s : State) (b : Bool)

theorem spec_raw_store (q0 : Position 3) (t : T3) (hm : (q0, t) ∈ rawStorePiece p s b) :
    Spec (shiftedStoreTile p s b q0 t) := by
  have hlt := start_lt b (step s b).1
  cases p
  · simp only [rawStorePiece, evenTerminal, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_start false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_bridgeStart false s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec_corner false s b
    · rw [run_eq]
      exact spec_run false s b i i.isLt
    · rw [term_first_eq false s b _ _ 0 rfl]
      exact spec_term false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by rw [rface_ret, rin_zero]; decide))
  · simp only [rawStorePiece, oddTerminal, ↓reduceIte,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_start true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_startSecond true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_bridgeStart true s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec_corner true s b
    · rw [run_eq]
      exact spec_run true s b i i.isLt
    · rw [term_first_eq true s b _ _ (-1) rfl]
      exact spec_term true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by rw [rface_ret, rin_zero]; decide))

theorem spec_store (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedStorePiece p s b) : Spec x := by
  simp only [shiftedStorePiece, List.mem_flatMap] at h
  obtain ⟨⟨q0, t⟩, hm, hx⟩ := h
  have hx' : x = (storeBridge p s b).2 ∨ x = shiftedStoreTile p s b q0 t := by
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl (congrArg Prod.snd hx)
      · exact Or.inr (congrArg Prod.snd hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inr (congrArg Prod.snd hx)
  rcases hx' with rfl | rfl
  · exact spec_bridge0 p s b
  · exact spec_raw_store p s b q0 t hm

theorem spec_return (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedReturnPiece p s b) :
    Spec x := by
  simp only [shiftedReturnPiece, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨i, hx⟩ := h
  have hlt : i.val < rlen p (step s b).1 := i.isLt
  by_cases hc : crossesDown p (step s b).1 i = true
  · simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hci : i.val = cDown p (step s b).1 := by
      rw [crossesDown_iff] at hc; simpa using hc
    rcases hx with hx | hx
    · rw [Prod.mk.injEq] at hx
      rw [hx.2, ret_eq]
      exact spec_ret p s b i.val hlt (by omega)
    · rw [Prod.mk.injEq] at hx
      rw [hx.2]
      exact spec_bridge1 p s b
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rw [Prod.mk.injEq] at hx
    rw [hx.2, ret_eq]
    by_cases hci : i.val = cDown p (step s b).1 + 1
    · rw [hci]
      exact spec_ret_in p s b (by omega)
    · exact spec_ret p s b i.val hlt hci

theorem spec_lotail (q : Position 3) (x : T3)
    (h : (q, x) ∈ (shiftedLoTail p s b).map fun (q, t) => (q, nativeLoTile p s b q t)) :
    Spec x := by
  have hy := store_y_gt (step s b).1
  cases p
  · simp only [shiftedLoTail, evenLoTail, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 5 1 0)
          (tile2 xm (.north (.lo false (step s b).2 0)) xp (.north (.lo false (step s b).2 1))) =
          loNF false (step s b).2 0 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec_lo false _ 0 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 6 1 0)
          (tile2 xm (.north (.lo false (step s b).2 1)) xp (.north (.lo false (step s b).2 2))) =
          loNF false (step s b).2 1 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec_lo false _ 1 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 7 1 0)
          (tile2 xm (.north (.lo false (step s b).2 2)) zp (.north (.lo false (step s b).2 3))) =
          loNF false (step s b).2 2 := by
        funext e
        by_cases h1 : e = xm
        · subst h1; simp [nativeLoTile, loNF, tile2]; decide
        · by_cases h2 : e = xp
          · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
              show (xp : Direction 3) ≠ xm by decide]
          · by_cases h3 : e = zp
            · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
                show (zp : Direction 3) ≠ xm by decide]
            · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
      rw [this]
      exact spec_lo false _ 2 (by decide)
  · simp only [shiftedLoTail, oddLoTail, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨-, rfl⟩ := h
    rw [northShift_low _ _ _ _ (by omega)]
    have : nativeLoTile true s b (pos 7 1 0)
        (tile2 xm (.north (.lo true (step s b).2 0)) zp (.north (.lo true (step s b).2 3))) =
        loNF true (step s b).2 0 := by
      funext e
      by_cases h1 : e = xm
      · subst h1; simp [nativeLoTile, loNF, tile2]; decide
      · by_cases h2 : e = xp
        · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
            show (xp : Direction 3) ≠ xm by decide]
        · by_cases h3 : e = zp
          · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
              show (zp : Direction 3) ≠ xm by decide]
          · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
    rw [this]
    exact spec_lo true _ 0 (by decide)

/-- **Every tile of a typed PROBE station is decoded consistently.** -/
theorem spec_station (q : Position 3) (x : T3) (h : (q, x) ∈ stationPiece p s b) : Spec x := by
  simp only [stationPiece, nativePiece, List.mem_append, List.mem_singleton] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact spec_reader p s b q x h
  · exact spec_store p s b q x h
  · exact spec_return p s b q x h
  · exact spec_lotail p s b q x h
  · simp only [guidePiece, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
    obtain ⟨i, -, rfl⟩ := h
    exact spec_guide p _ i
  · rw [Prod.mk.injEq] at h
    rw [h.2]
    exact spec_fork p (step s b).2

end Station

/-- **The PROBE station decoder is consistent on the typed station stock.** -/
theorem D_ok : DecoderOK Tile.Construction.Prefix.ProbeFamily.stationFamily.stock D := by
  intro x hx f l hf
  obtain ⟨p, s, b, q, hm⟩ := (Tile.Construction.Prefix.ProbeFamily.mem_stationFamily_stock_iff x).mp
      hx
  exact spec_station p s b q x hm f l hf

end Tile.Construction.Probe.TailRouteProbeDecoder



end

-- source: Tile.Construction.FrameZero.ProbeTailRouteProbeChain
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailRouteProbeChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.Construction.Probe.TailRouteReset (ne_opposite)

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnPoint returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

theorem mem_TS (p : Parity) (s : State) (b : Bool) (m : Move) (h : m ∈ stationPiece p s b) :
    m.2 ∈ TS :=
  (Tile.Construction.Prefix.ProbeFamily.mem_stationFamily_stock_iff m.2).mpr ⟨p, s, b, m.1, h⟩

section Pieces

variable (p : Parity) (s : State) (b : Bool)

end Pieces

end Tile.Construction.FrameZero.ProbeTailRouteProbeChain



end

-- source: Tile.Construction.Probe.StationFaces
section

set_option autoImplicit false

namespace Tile.Construction.Probe.StationFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.Construction.Probe.TailRouteReset (ne_opposite)

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

theorem D_some {f : Direction 3} {l : Label} {x : T3} (h : D f l = some x) :
    rface l = f ∧ rcv l = some x := by
  unfold D at h
  split_ifs at h with hf
  · exact ⟨hf.symm, h⟩

theorem rs_not_decoded {f : Direction 3} {l : Label} {x : T3} (hr : IsRS l)
    (h : D f l = some x) : False := by
  cases l with
  | resetStart p k => simp [D, rcv] at h
  | north _ => exact hr
  | guide _ _ _ => exact hr

theorem spec2_tile2 {d₁ d₂ : Direction 3} {g₁ g₂ : Label} (hne : d₁ ≠ d₂)
    (hin : rcv g₁ = some (tile2 d₁ g₁ d₂ g₂)) (hf : rface g₁ = d₁)
    (hout : Out d₂ g₂) : Spec2 (tile2 d₁ g₁ d₂ g₂) := by
  refine ⟨d₁, ⟨g₁, by simp [tile2], by simp [D, hf, hin]⟩, ?_⟩
  intro f l h h1
  simp only [tile2, h1, ↓reduceIte] at h
  by_cases h2 : f = d₂
  · subst h2
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    exact hout
  · simp [h2] at h

theorem spec2_tile3 {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : Label} (h12 : d₁ ≠ d₂)
    (h13 : d₁ ≠ d₃)
    (hin : rcv g₁ = some (tile3 d₁ g₁ d₂ g₂ d₃ g₃)) (hf : rface g₁ = d₁)
    (hout2 : Out d₂ g₂) (hout3 : Out d₃ g₃) : Spec2 (tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  refine ⟨d₁, ⟨g₁, by simp [tile3], by simp [D, hf, hin]⟩, ?_⟩
  intro f l h h1
  simp only [tile3, h1, ↓reduceIte] at h
  by_cases h2 : f = d₂
  · subst h2
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    exact hout2
  · by_cases h3 : f = d₃
    · subst h3
      simp only [h2, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hout3
    · simp [h2, h3] at h

section Reader

variable (p : Parity) (s : State) (b : Bool)

theorem spec2_lu : Spec2 (rawTile p s b .lu) := by
  show Spec2 (tile2 zm _ xp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_ln : Spec2 (rawTile p s b .ln) := by
  show Spec2 (tile2 xm _ xp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_pb : Spec2 (rawTile p s b .pb) := by
  show Spec2 (tile2 xm _ zm _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_bl : Spec2 (rawTile p s b .bl) := by
  show Spec2 (tile2 zp _ xp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_en : Spec2 (rawTile p s b .en) := by
  show Spec2 (tile3 xm _ ym _ yp _)
  exact spec2_tile3 (by decide) (by decide) rfl rfl (Or.inl ⟨id, rfl⟩) (Or.inl ⟨id, rfl⟩)

theorem spec2_branch : Spec2 (rawTile p s b .branch) := by
  show Spec2 (tile2 (if b then ym else yp) _ xm _)
  exact spec2_tile2 (by cases b <;> decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_branchBack : Spec2 (rawTile p s b .branchBack) := by
  show Spec2 (tile2 xp _ (if b then yp else ym) _)
  exact spec2_tile2 (by cases b <;> decide) rfl rfl (Or.inl ⟨id, by cases b <;> rfl⟩)

theorem spec2_branchLow : Spec2 (rawTile p s b .branchLow) := by
  show Spec2 (tile2 (if b then ym else yp) _ xm _)
  exact spec2_tile2 (by cases b <;> decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_reader (q : Position 3) (x : T3) (h : (q, x) ∈ readerPiece p s b) : Spec2 x := by
  simp only [readerPiece, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩
  · exact spec2_lu p s b
  · exact spec2_ln p s b
  · exact spec2_pb p s b
  · exact spec2_bl p s b
  · exact spec2_en p s b
  · exact spec2_branch p s b
  · exact spec2_branchBack p s b
  · exact spec2_branchLow p s b

end Reader

section Store

variable (p : Parity) (s : State) (b : Bool)

theorem spec2_start : Spec2 (startTile p s b) := by
  cases p
  · show Spec2 (tile2 xp _ zp _)
    exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
  · show Spec2 (tile2 xp _ xm _)
    exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_startSecond : Spec2 (startSecondTile p s b) := by
  show Spec2 (tile2 xp _ zp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_bridgeStart : Spec2 (bridgeStartTile p s b) := by
  show Spec2 (tile2 zm _ zp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_corner : Spec2 (northCornerTile p s b) := by
  show Spec2 (tile2 zm _ yp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_run (i : ℕ) (hi : i < kOf (transition p s b)) :
    Spec2 (runNF (transition p s b) i) := by
  unfold runNF
  refine spec2_tile2 (by decide) ?_ rfl ?_
  · simp only [rcv, hi, ↓reduceIte]
    rfl
  · split_ifs
    · exact Or.inl ⟨id, rfl⟩
    · exact Or.inl ⟨id, rfl⟩

theorem spec2_bridge0 : Spec2 (bridge0NF (transition p s b)) :=
  spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_term : Spec2 (termNF (transition p s b)) := by
  unfold termNF
  cases p
  · exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
  · exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

end Store

section Return

variable (p : Parity) (s : State) (b : Bool)

theorem spec2_ret (i : ℕ) (hi : i < rlen p (step s b).1)
    (hcin : i ≠ cDown p (step s b).1 + 1) : Spec2 (retNF (transition p s b) i) := by
  have hio := ret_in_ne_out p (step s b).1 i hi
  rw [retNF_tr]
  simp only [hcin, ↓reduceIte]
  refine spec2_tile2 hio ?_ rfl ?_
  · rw [rcv_ret _ _ hi, retNF_tr]
    simp only [hcin, ↓reduceIte]
  · split_ifs with h1 h2
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_bridge1, h1, rout_cDown]
      rfl
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_ret]
      exact ret_in_succ p _ i h2
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_lo0]
      have : i = rlen p (step s b).1 - 1 := by omega
      rw [this, rout_last]
      rfl

theorem spec2_ret_in (hcin : cDown p (step s b).1 + 1 < rlen p (step s b).1) :
    Spec2 (retNF (transition p s b) (cDown p (step s b).1 + 1)) := by
  have hio := ret_in_ne_out p (step s b).1 _ hcin
  have hc : ¬ (cDown p (step s b).1 + 1 = cDown p (step s b).1) := by omega
  rw [retNF_tr]
  simp only [hc, ↓reduceIte]
  refine spec2_tile2 hio ?_ ?_ ?_
  · show some (retNF (transition p s b) (cDown p (step s b).1 + 1)) = _
    rw [retNF_tr]
    simp only [hc, ↓reduceIte]
  · rw [rface_bridge1, rin_cIn]
  · split_ifs with h2
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_ret]
      exact ret_in_succ p _ _ h2
    · exfalso
      have := cDown_lt p (step s b).1
      omega

theorem spec2_bridge1 : Spec2 (bridge1NF (transition p s b)) :=
  spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

end Return

theorem spec2_lo (p : Parity) (q : State) (k : ℕ) (hk : k < 3) : Spec2 (loNF p q k) := by
  unfold loNF
  refine spec2_tile2 (by decide) ?_ ?_ ?_
  · simp [rcv, hk, loNF]
  · simp only [rface]
    have : k ≠ 3 := by omega
    simp [this]
  · split_ifs with h
    · exact Or.inl ⟨id, rfl⟩
    · refine Or.inl ⟨id, ?_⟩
      simp only [rface]
      have h3 : ¬ (k + 1 = 3) := fun h3 => h (Or.inl (by omega))
      rw [if_neg h3]
      rfl

theorem spec2_guide (p : Parity) (n : State) (i : Fin 63) : Spec2 (guideTile p n i) := by
  rw [guide_eq]
  refine spec2_tile2 (guide_in_ne_out i) ?_ ?_ ?_
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      rfl
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      have hinc : incoming i = .edge ⟨i.val - 1, by omega⟩ := by simp [incoming, h0]
      rw [hinc]
      show some (guideTile p n ⟨i.val - 1 + 1, _⟩) = _
      rw [hi, guide_eq, hinc]
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      exact gin_zero.symm
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      simp only [incoming, h0, ↓reduceIte]
      show gin ⟨i.val - 1 + 1, _⟩ = gin i
      rw [hi]
  · refine Or.inl ⟨?_, ?_⟩
    · unfold outgoing
      split_ifs <;> exact id
    · by_cases hl : i.val + 1 < 63
      · simp only [outgoing, hl, ↓reduceDIte, rface]
        exact guide_in_succ i hl
      · have : i = 62 := Fin.ext (by have := i.isLt; omega)
        subst this
        show xm = (gout 62).opposite
        rw [gout_last]
        rfl

theorem spec2_fork (p : Parity) (n : State) : Spec2 (forkT p n) :=
  spec2_tile3 (by decide) (by decide) rfl rfl (Or.inl ⟨id, rfl⟩) (Or.inr ⟨trivial, rfl⟩)

section Station

variable (p : Parity) (s : State) (b : Bool)

theorem spec2_raw_store (q0 : Position 3) (t : T3) (hm : (q0, t) ∈ rawStorePiece p s b) :
    Spec2 (shiftedStoreTile p s b q0 t) := by
  have hlt := start_lt b (step s b).1
  cases p
  · simp only [rawStorePiece, evenTerminal, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_start false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_bridgeStart false s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec2_corner false s b
    · rw [run_eq]
      exact spec2_run false s b i i.isLt
    · rw [term_first_eq false s b _ _ 0 rfl]
      exact spec2_term false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl
        (Or.inl ⟨id, by rw [rface_ret, rin_zero]; rfl⟩)
  · simp only [rawStorePiece, oddTerminal, ↓reduceIte,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_start true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_startSecond true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_bridgeStart true s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec2_corner true s b
    · rw [run_eq]
      exact spec2_run true s b i i.isLt
    · rw [term_first_eq true s b _ _ (-1) rfl]
      exact spec2_term true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl
        (Or.inl ⟨id, by rw [rface_ret, rin_zero]; rfl⟩)

theorem spec2_store (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedStorePiece p s b) :
    Spec2 x := by
  simp only [shiftedStorePiece, List.mem_flatMap] at h
  obtain ⟨⟨q0, t⟩, hm, hx⟩ := h
  have hx' : x = (storeBridge p s b).2 ∨ x = shiftedStoreTile p s b q0 t := by
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl (congrArg Prod.snd hx)
      · exact Or.inr (congrArg Prod.snd hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inr (congrArg Prod.snd hx)
  rcases hx' with rfl | rfl
  · exact spec2_bridge0 p s b
  · exact spec2_raw_store p s b q0 t hm

theorem spec2_return (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedReturnPiece p s b) :
    Spec2 x := by
  simp only [shiftedReturnPiece, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨i, hx⟩ := h
  have hlt : i.val < rlen p (step s b).1 := i.isLt
  by_cases hc : crossesDown p (step s b).1 i = true
  · simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hci : i.val = cDown p (step s b).1 := by
      rw [crossesDown_iff] at hc; simpa using hc
    rcases hx with hx | hx
    · rw [Prod.mk.injEq] at hx
      rw [hx.2, ret_eq]
      exact spec2_ret p s b i.val hlt (by omega)
    · rw [Prod.mk.injEq] at hx
      rw [hx.2]
      exact spec2_bridge1 p s b
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rw [Prod.mk.injEq] at hx
    rw [hx.2, ret_eq]
    by_cases hci : i.val = cDown p (step s b).1 + 1
    · rw [hci]
      exact spec2_ret_in p s b (by omega)
    · exact spec2_ret p s b i.val hlt hci

theorem spec2_lotail (q : Position 3) (x : T3)
    (h : (q, x) ∈ (shiftedLoTail p s b).map fun (q, t) => (q, nativeLoTile p s b q t)) :
    Spec2 x := by
  have hy := store_y_gt (step s b).1
  cases p
  · simp only [shiftedLoTail, evenLoTail, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 5 1 0)
          (tile2 xm (.north (.lo false (step s b).2 0)) xp (.north (.lo false (step s b).2 1))) =
          loNF false (step s b).2 0 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec2_lo false _ 0 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 6 1 0)
          (tile2 xm (.north (.lo false (step s b).2 1)) xp (.north (.lo false (step s b).2 2))) =
          loNF false (step s b).2 1 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec2_lo false _ 1 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 7 1 0)
          (tile2 xm (.north (.lo false (step s b).2 2)) zp (.north (.lo false (step s b).2 3))) =
          loNF false (step s b).2 2 := by
        funext e
        by_cases h1 : e = xm
        · subst h1; simp [nativeLoTile, loNF, tile2]; decide
        · by_cases h2 : e = xp
          · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
              show (xp : Direction 3) ≠ xm by decide]
          · by_cases h3 : e = zp
            · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
                show (zp : Direction 3) ≠ xm by decide]
            · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
      rw [this]
      exact spec2_lo false _ 2 (by decide)
  · simp only [shiftedLoTail, oddLoTail, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨-, rfl⟩ := h
    rw [northShift_low _ _ _ _ (by omega)]
    have : nativeLoTile true s b (pos 7 1 0)
        (tile2 xm (.north (.lo true (step s b).2 0)) zp (.north (.lo true (step s b).2 3))) =
        loNF true (step s b).2 0 := by
      funext e
      by_cases h1 : e = xm
      · subst h1; simp [nativeLoTile, loNF, tile2]; decide
      · by_cases h2 : e = xp
        · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
            show (xp : Direction 3) ≠ xm by decide]
        · by_cases h3 : e = zp
          · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
              show (zp : Direction 3) ≠ xm by decide]
          · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
    rw [this]
    exact spec2_lo true _ 0 (by decide)

/-- **Every tile of a typed PROBE station has one decoded input and outputs elsewhere.** -/
theorem spec2_station (q : Position 3) (x : T3) (h : (q, x) ∈ stationPiece p s b) : Spec2 x := by
  simp only [stationPiece, nativePiece, List.mem_append, List.mem_singleton] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact spec2_reader p s b q x h
  · exact spec2_store p s b q x h
  · exact spec2_return p s b q x h
  · exact spec2_lotail p s b q x h
  · simp only [guidePiece, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
    obtain ⟨i, -, rfl⟩ := h
    exact spec2_guide p _ i
  · rw [Prod.mk.injEq] at h
    rw [h.2]
    exact spec2_fork p (step s b).2

end Station

theorem spec2 (x : T3) (hx : x ∈ TS) : Spec2 x := by
  obtain ⟨p, s, b, q, hm⟩ := (Tile.Construction.Prefix.ProbeFamily.mem_stationFamily_stock_iff x).mp
      hx
  exact spec2_station p s b q x hm

/-- Inside `Spec2`, the decoder returns the tile only on the designated face. -/
theorem spec2_decoded {x : T3} {fin : Direction 3}
    (hout : ∀ f l, x f = some l → f ≠ fin → Out f l)
    {f : Direction 3} {l : Label} (hf : x f = some l) (hd : D f l = some x) : f = fin := by
  by_contra hne
  rcases hout f l hf hne with ⟨_, hr⟩ | ⟨hrs, _⟩
  · exact ne_opposite f ((D_some hd).1.symm.trans hr)
  · exact rs_not_decoded hrs hd

theorem inF_eq {x : T3} (hx : x ∈ TS) {fin : Direction 3}
    (hout : ∀ f l, x f = some l → f ≠ fin → Out f l)
    (hin : ∃ l, x fin = some l ∧ D fin l = some x) : inF x = fin := by
  have hex : ∃ f, ∃ l, x f = some l ∧ D f l = some x := ⟨fin, hin⟩
  unfold inF
  rw [dif_pos hex]
  obtain ⟨l, hl, hd⟩ := Classical.choose_spec hex
  exact spec2_decoded hout hl hd

/-- **The input face carries a label, decoded to the tile.** -/
theorem in_face {x : T3} (hx : x ∈ TS) : ∃ l, x (inF x) = some l ∧ D (inF x) l = some x := by
  obtain ⟨fin, hin, hout⟩ := spec2 x hx
  rw [inF_eq hx hout hin]
  exact hin

/-- **Every labelled face is the input or an output.** -/
theorem face_cases {x : T3} (hx : x ∈ TS) {f : Direction 3} {l : Label} (hf : x f = some l) :
    (f = inF x ∧ D f l = some x) ∨ (f ≠ inF x ∧ Out f l) := by
  obtain ⟨fin, hin, hout⟩ := spec2 x hx
  rw [inF_eq hx hout hin]
  by_cases h : f = fin
  · subst h
    obtain ⟨l', hl', hd⟩ := hin
    rw [hf] at hl'
    cases hl'
    exact Or.inl ⟨rfl, hd⟩
  · exact Or.inr ⟨h, hout f l hf h⟩

/-- The decoder returns a station tile only on its designated input. -/
theorem decoded_eq {x : T3} (hx : x ∈ TS) {f : Direction 3} {l : Label} (hf : x f = some l)
    (hd : D f l = some x) : f = inF x := by
  rcases face_cases hx hf with ⟨h, _⟩ | ⟨_, ⟨_, hr⟩ | ⟨hrs, _⟩⟩
  · exact h
  · exact absurd ((D_some hd).1.symm.trans hr) (ne_opposite f)
  · exact (rs_not_decoded hrs hd).elim

/-- A reset-start port of a station tile sits on `yp`, off the input. -/
theorem rs_face {x : T3} (hx : x ∈ TS) {f : Direction 3} {l : Label} (hf : x f = some l)
    (hrs : IsRS l) : f = yp := by
  rcases face_cases hx hf with ⟨_, hd⟩ | ⟨_, ⟨hn, _⟩ | ⟨_, h⟩⟩
  · exact (rs_not_decoded hrs hd).elim
  · exact (hn hrs).elim
  · exact h

end Tile.Construction.Probe.StationFaces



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

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

/-- The seam fork of the lane of side `s` (installed in frame `s + 2`) sends `seamLabel s p`
across its output face, and the apex head of the same side and parity carries exactly that
label on the opposite face. Four sides × two parities, decided by the kernel. -/
theorem seamFork_bonds_apexHead (s : Fin 4) (p : Bool) :
    seamFork (s + 2) p (outputDir (s + 2)) = some (seamLabel s p) ∧
      apexHead s p (outputDir (s + 2)).opposite = some (seamLabel s p) := by
  fin_cases s <;> cases p <;> decide +kernel

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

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

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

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

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_ne_zero {j : Fin 4} (hj : j ≠ 0) : digit j ≠ '0' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

theorem Shaped.ne_digit {ℓ : String} (h : Shaped ℓ) {j : Fin 4} (hj : j ≠ 0) :
    lastChar ℓ ≠ some (digit j) := by
  intro hd
  rcases h with hc | hc
  · exact digit_ne_rbracket hj (Option.some.inj (hd.symm.trans hc))
  · exact digit_ne_zero hj (Option.some.inj (hd.symm.trans hc))

theorem Shaped.unframed {m : String} (h : Shaped m) : Unframed m := by
  intro j hj ℓ hm
  exact h.ne_digit hj (by rw [hm, lastChar_label hj])

theorem Closed.unframed {m : String} (h : Closed m) : Unframed m :=
  Shaped.unframed (Or.inl h)

theorem unframed_of_closed_or_side {ℓ : String} (h : Closed ℓ ∨ ∃ a, ℓ = a ++ "#side0") :
    Unframed ℓ := by
  rcases h with h | ⟨a, rfl⟩
  · exact Closed.unframed h
  · refine Shaped.unframed (Or.inr ?_)
    rw [lastChar_append _ (by decide)]
    rfl

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

/-- A closed source label framed in any frame never equals a `0`-terminated source label framed
in any frame. -/
theorem label_ne_of_closed_zero {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' = some '0') : label j ℓ ≠ label j' ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero]
    intro h
    by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      subst h
      exact absurd (hℓ0.symm.trans hℓ') (by decide)
    · have h1 : lastChar (label j ℓ) = some '0' := by rw [h, hℓ']
      rw [lastChar_label hj] at h1
      exact digit_ne_zero hj (Option.some.inj h1)
  · exact label_ne_of_closed hj' hℓ (by rw [hℓ']; decide)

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

theorem penult_side (a : String) (j : Fin 4) :
    penult (a ++ ("#side" ++ toString j.val)) = some 'e' := by
  rw [penult_append _ (by fin_cases j <;> decide)]
  fin_cases j <;> rfl

/-- A side-tagged label is unframed. -/
theorem unframed_side (a : String) (j : Fin 4) :
    Unframed (a ++ ("#side" ++ toString j.val)) := by
  intro j'' hj'' ℓ h
  have h1 := penult_side a j
  rw [h, penult_label hj''] at h1
  exact absurd (Option.some.inj h1) (by decide)

/-- A side-tagged label is not closed. -/
theorem side_not_closed (a : String) (j : Fin 4) :
    ¬ Closed (a ++ ("#side" ++ toString j.val)) := by
  intro h
  have h1 : lastChar (a ++ ("#side" ++ toString j.val)) = some ']' := h
  rw [lastChar_append _ (by fin_cases j <;> decide)] at h1
  revert h1
  fin_cases j <;> decide

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (oldFork seamLabel outputDir Delete6)

open Tile.Construction.FrameZero.ApexSeamRepair (seamFork seamRepairAll)

open Tile.Construction.Frames.Frozen (label suffix tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

theorem tile_turn (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turn j e) = (t e).map (label j) := by
  change (t ((turn j).symm (turn j e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem turn_opp (j : Fin 4) (e : Direction 3) : turn j e.opposite = (turn j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem mem_installed_iff (F : Tile.Construction.Family.Family String) (x : PhysicalTile 3 String) :
    x ∈ (installed F).stock ↔ ∃ y ∈ F.stock, seamRepairAll y = x := by
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- An installed tile is a surviving v7g tile of the family, or the seam key that replaced an
old fork of the family (as `Tile.Construction.Family.ExemptWorld.mem_installed_family_cases`). -/
theorem mem_installed_cases {F : Tile.Construction.Family.Family String} {x : PhysicalTile 3 String}
    (hx : x ∈ (installed F).stock) :
    (x ∈ F.stock ∧ ¬ Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = seamFork j p ∧ oldFork j p ∈ F.stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_iff F x).1 hx
  by_cases hd : Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

/-- The output face of an old fork carries the framed side-zero reset-terminal label. -/
theorem oldFork_output (j : Fin 4) (p : Bool) :
    oldFork j p (outputDir j) = some (label j (sideZeroLabel p)) := by
  unfold oldFork outputDir
  rw [tile_turn]
  rfl

theorem lastChar_sideZero (p : Bool) : lastChar (sideZeroLabel p) = some '0' := by
  rw [lastChar_append _ (by decide)]
  rfl

/-- The seam label is the frame-`2` image of a side-tagged (not closed) source label. -/
theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    seamLabel s p = label 2 (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) := rfl

theorem lastChar_seamSpell (s : Fin 4) (p : Bool) :
    lastChar (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) ≠ some ']' := by
  change lastChar (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
      ("#side" ++ toString s.val)) ≠ _
  rw [lastChar_append _ (by fin_cases s <;> decide)]
  fin_cases s <;> decide

/-- A seam fork's output face never carries a closed framed label. -/
theorem seamFork_output_ne (j'' : Fin 4) (p : Bool) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) :
    seamFork j'' p (outputDir j'') ≠ some (label j ℓ) := by
  rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output, seamLabel_eq]
  intro h
  exact label_ne_of_closed (by decide) hℓ (lastChar_seamSpell _ p) (Option.some.inj h).symm

/-- **The installed tile presents the framed label on the turned face** (a closed label is never
on the replaced output face of an old fork). -/
theorem inst_face (j : Fin 4) (u : PhysicalTile 3 String) (e0 : Direction 3) (ℓ : String)
    (hℓ : Closed ℓ) (hu : u e0 = some ℓ) :
    seamRepairAll (tile j u) (turn j e0) = some (label j ℓ) := by
  by_cases hdel : Delete6 (tile j u)
  · obtain ⟨j'', p, -, hold⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    rw [hold, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    by_cases hout : turn j e0 = outputDir j''
    · exfalso
      have h1 : tile j u (turn j e0) = some (label j ℓ) := by
        rw [tile_turn, hu]
        rfl
      rw [hout, hold, oldFork_output] at h1
      exact label_ne_of_closed_zero hℓ (lastChar_sideZero p) (Option.some.inj h1).symm
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hold,
        tile_turn, hu]
      rfl
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hdel, tile_turn,
      hu]
    rfl

/-- **A framed source tile presents a framed class label only in its own frame.** -/
theorem framed_frame_eq {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Shaped ℓ) (hℓc : Cls ℓ)
    {d : Direction 3} (h : tile j' y d = some (label j ℓ)) : j' = j := by
  by_contra hjj
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero] at hml
    have hj : j ≠ 0 := fun h0 => hjj h0.symm
    have hcm : Cls m := by
      rw [hml]
      exact hCls _ _ hℓc
    exact hcls y hy _ m hm hcm j hj ℓ hml
  · by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at hml
      have h1 : lastChar ℓ = some (digit j') := by rw [← hml, lastChar_label hj']
      exact hℓ.ne_digit hj' h1
    · have h1 : some (digit j') = some (digit j) := by
        rw [← lastChar_label hj', ← lastChar_label hj, hml]
      exact hjj (digit_injective hj' hj (Option.some.inj h1))

/-- **Receivers in a frozen-frame family at a framed closed class label come from the same frame
and the frame-zero face.** -/
theorem framed_recv {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) (hℓc : Cls ℓ)
    {d0 : Direction 3} (h : tile j' y (turn j d0) = some (label j ℓ)) :
    j' = j ∧ y d0 = some ℓ := by
  have hjj := framed_frame_eq hy hCls hcls (Or.inl hℓ) hℓc h
  subst hjj
  refine ⟨rfl, ?_⟩
  rw [tile_turn] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  rw [hm, Tile.Construction.Frames.Frozen.label_injective j' hml]

/-- **The installed fibre of a frozen-frame family at a framed closed class label.**  In the
frame of the label it is the installation image of the frame-zero fibre; in every other frame it
is empty.  `hk` identifies the v7g family `F` as the frame-`j'` image of the frame-zero family
`F0`; `hcls` says the class labels of `F0` are unframed; `hside` that the side-zero
reset-terminal tag of the old forks is in the class (it is read on the output face of a seam
fork of another frame). -/
theorem recv_frame (F0 F : Tile.Construction.Family.Family String) (j' : Fin 4)
    (hk : F.stock = F0.stock.image (tile j'))
    (Cls : String → Prop) (hCls : ∀ a b, Cls a → Cls (a ++ b)) (hcls : ClassShaped F0 Cls)
    (hside : ∀ p, Cls (sideZeroLabel p))
    (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hℓc : Cls ℓ) (d0 : Direction 3) :
    Recv F (turn j d0) (label j ℓ) =
      if j' = j then (F0.fibre d0 (some ℓ)).image (fun y => seamRepairAll (tile j y)) else ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxs, hxd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    rcases mem_installed_cases hxs with ⟨hold, hnd⟩ | ⟨j'', p, -, rfl, hold⟩
    · rw [hk] at hold
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
      obtain ⟨rfl, hyd⟩ := framed_recv hy hCls hcls hℓ hℓc hxd
      rw [if_pos rfl]
      refine Finset.mem_image.mpr ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hyd⟩, ?_⟩
      exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hnd
    · rw [hk] at hold
      obtain ⟨y0, hy0, hy0e⟩ := Finset.mem_image.mp hold
      -- the old fork of frame `j''` is the frame-`j'` image of `y0`: so `j' = j''`
      have hfr : j' = j'' := by
        have hout : tile j' y0 (turn j'' Tile.Construction.Race.Race55Source.yp) =
            some (label j'' (sideZeroLabel p)) := by
          rw [hy0e]
          exact oldFork_output j'' p
        exact framed_frame_eq hy0 hCls hcls (Or.inr (lastChar_sideZero p)) (hside p) hout
      subst hfr
      by_cases hout : turn j d0 = outputDir j'
      · rw [hout] at hxd
        exact absurd hxd (seamFork_output_ne j' p hℓ)
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hy0e]
          at hxd
        obtain ⟨rfl, hyd⟩ := framed_recv hy0 hCls hcls hℓ hℓc hxd
        rw [if_pos rfl]
        refine Finset.mem_image.mpr ⟨y0, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy0, hyd⟩,
            ?_⟩
        rw [hy0e, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
  · intro hx
    by_cases hjj : j' = j
    · subst hjj
      rw [if_pos rfl] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hyd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, inst_face j' y d0 ℓ hℓ hyd⟩
      refine (mem_installed_iff F _).mpr ⟨tile j' y, ?_, rfl⟩
      rw [hk]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · rw [if_neg hjj] at hx
      exact absurd hx (Finset.notMem_empty _)

/-- **Every label of the structural Q6E source is unframed** (closed or side-zero tagged,
`Tile.Construction.Prefix.EvenSourceLabels.base_closed`). -/
theorem classShaped_q6e (Cls : String → Prop) :
    ClassShaped Tile.Construction.Prefix.Lo3PrefixEven.sourceBase Cls :=
  fun y hy d m hm _ =>
      unframed_of_closed_or_side (Tile.Construction.Prefix.EvenSourceLabels.base_closed y hy d m hm)

/-- Every RACE55 source label is side-tagged. -/
theorem race55_label (y : PhysicalTile 3 String) (hy : y ∈
    Tile.Construction.Race.Race55Source.stringFamily.stock)
    (d : Direction 3) (m : String) (hm : y d = some m) :
    ∃ (a : String) (j : Fin 4), m = a ++ ("#side" ++ toString j.val) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  change (Tile.Construction.Race.Race55Source.typedTile i d).map
      Tile.Construction.Race.Race55Source.spell = some m at hm
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact ⟨_, g.1, rfl⟩

/-- **Every label of the RACE55 source is side-tagged, hence unframed.** -/
theorem classShaped_race55 (Cls : String → Prop) :
    ClassShaped Tile.Construction.Race.Race55Source.stringFamily Cls := by
  intro y hy d m hm _
  obtain ⟨a, j, rfl⟩ := race55_label y hy d m hm
  exact unframed_side a j

/-- **The RACE55 source never carries a closed label**: its frame-zero fibre at a closed label
is empty (so is its installed fibre at a framed closed label, by `recv_frame`). -/
theorem race55_fibre_empty (d : Direction 3) (ℓ : String) (hℓ : Closed ℓ) :
    Tile.Construction.Race.Race55Source.stringFamily.fibre d (some ℓ) = ∅ := by
  ext x
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hd⟩
  obtain ⟨a, j, rfl⟩ := race55_label x hx d ℓ hd
  exact side_not_closed a j hℓ

end Tile.Construction.FrameZero.ProbeTailOwnFibre



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnClass
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre (sideZeroLabel)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem p5Cls_append (a b : String) (h : P5Cls a) : P5Cls (a ++ b) := h.append b

/-- **The side-zero reset-terminal tag of the old forks is in the class.** -/
theorem sideZero_headIn (p : Bool) : P5Cls (sideZeroLabel p) :=
  (resetTerminal_headIn p).append _

end Tile.Construction.FrameZero.ProbeTailOwnClass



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

end Tile.Construction.Probe.TailProbeUnion



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- All generations contain the same number of probe stations. -/
theorem probeWord_row_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 6 * ds.length + 19 := by
  rw [probeWord_eq_cons_tail, List.length_cons, probeTail_length]

/-- The machine's initial word/chain coupling propagates to every generation
because decrement preserves the number of value digits. -/
theorem row_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeWord (rowWord ds k)).length = m + 2 := by
  rw [probeWord_row_length] at hlen ⊢
  exact hlen

/-- Under the machine coupling, the tail has exactly `m + 1` stations. -/
theorem tail_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeTail ds k).length = m + 1 := by
  have h := row_length_of_coupling m ds hlen k
  rw [probeWord_eq_cons_tail, List.length_cons] at h
  omega

end Tile.Construction.Probe.RowFrame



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

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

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

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Probe.TailOwnPlatform
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zp)

open Tile.Construction.FrameZero.ApexSeamRepair (seamRepairAll)

open Tile.Construction.Frames.Frozen (label tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnBase

theorem recv_eq_empty {k : Inv.Fam} {m : String} (h : Absent k m) (d : Direction 3) :
    Recv (Inv.family k) d m = ∅ := by
  ext x
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hd⟩
  exact h x hx d hd

theorem z10b_stock (j' : Fin 4) :
    (Inv.family (.z10b j')).stock = Tile.Construction.FrameZero.Z10BStructural.base.stock.image
        (tile j') := by
  change
      (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.FrameZero.Z10BStructural.base).stock = _
  exact Tile.Construction.Frames.Frozen.stock_family _ _

theorem q6e_stock (j' : Fin 4) :
    (Inv.family (.q6e j')).stock = Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock.image
        (tile j') := by
  change
      (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock = _
  exact Tile.Construction.Frames.Frozen.stock_family _ _

theorem race55_stock (j' : Fin 4) :
    (Inv.family (.race55 j')).stock = Tile.Construction.Race.Race55Source.stringFamily.stock.image
        (tile j') := by
  change (if j'.val = 0 then Tile.Construction.Race.Race55Source.stringFamily
    else Tile.Construction.Frames.Frozen.family j'
            Tile.Construction.Race.Race55Source.stringFamily).stock = _
  by_cases h : j'.val = 0
  · have h0 : j' = 0 := Fin.ext h
    subst h0
    rw [if_pos (show ((0 : Fin 4)).val = 0 from rfl)]
    ext t
    simp only [Finset.mem_image, Tile.Construction.Frames.Frozen.tile_zero]
    constructor
    · intro ht
      exact ⟨t, ht, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  · rw [if_neg h]
    exact Tile.Construction.Frames.Frozen.stock_family _ _

/-- **The installed structural Q6E fibre** at a framed closed class label. -/
theorem recv_q6e (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ) (d0 : Direction 3) :
    Recv (Inv.family (.q6e j')) (turn j d0) (label j ℓ) =
      if j' = j then (Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre d0 (some ℓ)).image
                      (inst j)
      else ∅ :=
  recv_frame _ _ j' (q6e_stock j') P5Cls p5Cls_append (classShaped_q6e P5Cls) sideZero_headIn
    j ℓ hℓ hc d0

/-- **The installed RACE55 fibre** at a framed closed class label is empty. -/
theorem recv_race55 (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (d0 : Direction 3) :
    Recv (Inv.family (.race55 j')) (turn j d0) (label j ℓ) = ∅ := by
  rw [recv_frame _ _ j' (race55_stock j') P5Cls p5Cls_append (classShaped_race55 P5Cls)
    sideZero_headIn j ℓ hℓ hc d0, race55_fibre_empty d0 ℓ hℓ, Finset.image_empty]
  split_ifs <;> rfl

end Tile.Construction.Probe.TailOwnPlatform



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

/-- PROBE's north LO source names begin with P, including both parities. -/
theorem probe_north_head (port : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    Head (Tile.Construction.Prefix.ProbeReader.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.PrefixeTypedProbe.probe_name_stem s
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
      Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> ((
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The complete PROBE typed spelling grammar. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.guidePortSpell] <;> ((
                                                                   (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> ((
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- The exact physical renderer preserves the selected query prefix. -/
theorem foreign_query_rendered (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render (g,j)) := by
  have h : QueryStem g := by
    rcases hg with ⟨k,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨k,_,rfl⟩ |
      ⟨ph,bit,first,final,n,rfl⟩ | rfl
    · exact live_reset_query μ p k
    · exact dormant_reset_query μ p s
    · exact tail_query μ p k
    · exact excursion_query μ p ph bit first final n
    · exact gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Intake.TailRuns
section

open Tile.Construction.Return.RetNativeJ (rotD rotP claimPos)

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Intake.TailRuns

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

section Coupling

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Model.Params (paddedBitsLE)

/-- The value of padded little-endian digits. -/
theorem val_paddedBitsLE : ∀ (w v : ℕ), val (paddedBitsLE w v) = v % 2 ^ w
  | 0, v => by simp [paddedBitsLE, val, Nat.mod_one]
  | w + 1, v => by
      simp only [paddedBitsLE, val]
      rw [val_paddedBitsLE w (v / 2), pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- **The height fits its width** (the width fixed point). -/
theorem heightR5_lt (n : ℕ) : Tile.Construction.Model.Scale.heightR5 n < 2 ^
    (Tile.Construction.Model.Scale.widths n).2 := by
  have hf := congrArg Prod.snd (Tile.Construction.Model.Scale.widths_fixed n)
  simp only [Tile.Construction.Model.Scale.widthStep] at hf
  have hs := Nat.lt_size_self (Tile.Construction.Model.Scale.heightR5 n)
  have hle : Nat.size (Tile.Construction.Model.Scale.heightR5 n) ≤
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [← hf]; exact le_max_right _ _
  exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hle)

/-- **The delivered probe digits encode the block height.** -/
theorem val_seedProbe (n : ℕ) :
    val (Tile.Construction.Seed.MacroSeedWord.seedProbe n) =
        Tile.Construction.Model.Scale.heightR5 n := by
  rw [Tile.Construction.Seed.MacroSeedWord.seedProbe, val_paddedBitsLE]
  exact Nat.mod_eq_of_lt (heightR5_lt n)

end Coupling

section Bridge

open Tile.Construction.Race.Race55Source (aIn aOut nativeTile)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

open Tile.Construction.Passes.Choice (Entry)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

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

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem head_ne_query {L : String} (hH : Head L) (turn : Fin 4)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn L ≠ Tile.Construction.Family.F0DelayTagged.render
        (g,j) :=
  (hH.frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem head_ne_final {L : String} (hH : Head L) (turn : Fin 4)
    (a : Params) (j : Fin 4) (d : Direction 3) (lab : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,lab)) :
    Tile.Construction.Frames.Frozen.label turn L ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered lab j := by
  obtain ⟨ph,bit,first,final,hkey⟩ := key_deposit a
  rw [hkey] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply head_ne_query hH turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false,by rfl,rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply head_ne_query hH turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- No face of a new deposit tile carries a framed headed label that some U5 tile carries. -/
theorem N_no_head {L : String} (hH : Head L) (turn : Fin 4) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn L))
    (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn L) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,lab,hf,_,hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query hH turn a.1 a.2.1 _
      (Or.inl ⟨key a,Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a,rfl⟩) j hspell
  · have hold : y ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hy
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      y hold dy _ hyl hfresh.symm
  · exact head_ne_final hH turn a j d lab hf hspell

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Family.FProbeSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)

open Tile.Construction.Family.ProbeTailFCombinedTransport (heads)

/-- No installed F frame presents a framed PROBE label. -/
theorem probe_absent (j k : Fin 4) (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
      (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeReader.labelSpell
          l)) :=
  Tile.Construction.Family.ProbeTailFCombinedTransport.probe_absent f_source_ok j k l

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

/-- The APEX rotation `rotP 2 s` on a flat offset is the lane turn `rotSide (opp s)`. -/
theorem rotP_flat (s : Fin 4) (a : Position 3) (ha : a 2 = 0) :
    ((Tile.Construction.Return.RetNativeJ.rotP 2 s a 0,
        Tile.Construction.Return.RetNativeJ.rotP 2 s a 1, Tile.Construction.Return.RetNativeJ.rotP 2
        s a 2 - 14) :
        Tile.Construction.Model.Scale.Pt) = rotSide (opp s) (a 0, a 1, -14) := by
  fin_cases s <;>
    simp [Tile.Construction.Return.RetNativeJ.rotP, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
      QuarterTurn.rotatePosition, opp, rotSide, ha]

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Intake.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem seam_eq : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam =
    Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        Tile.Construction.Labels.Inventory.r5Inventory := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The seam repair of a pre-repair tile lies in the seam inventory. -/
theorem seam_mem_U5 {f : Tile.Construction.Labels.Inventory.Fam} {T : PhysicalTile 3 String}
    (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  rw [seam_eq,Tile.Construction.FrameZero.ApexSeamRepair.stock_mapInventory]
  exact Finset.mem_image_of_mem _ (Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f,hT⟩)

end

end Tile.Construction.Intake.Stock



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at rotP_flat)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- An APEX tile is the lane point `(a₀+32L+17, a₁+17h+56, -14)`. -/
theorem apex_lane (context : ReceiverContext code) (index : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.apex index)).1 =
      context.place ![Tile.Construction.Intake.TailConcrete.apexOff index 0 + 32 *
          Lz code.tiles.length + 17,
        Tile.Construction.Intake.TailConcrete.apexOff index 1 + 17 * hz code.tiles.length + 56,
            -14] := by
  show Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  rw [Position.translate, add_comm, ← Position.translate, context_centre,
    translate_centre_eq_at, rotP_flat context.side _ hz0, place_eq_at]
  congr 2
  simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Intake.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Chain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem place_step (c : ReceiverContext code) (p : Position 3) (d : Direction 3) :
    c.place (Position.translate d.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn d).step (c.place p) :=
  (Tile.Construction.Family.FamNativeIntake.laneFrame code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side)).step p d

end

end Tile.Construction.Intake.Chain



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem height_val (c : ReceiverContext code) : Tile.Construction.Probe.Word.val c.fields.ds =
    c.height := by
  rw [c.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
  show _ = receiverHeight _
  rw [receiverHeight_eq]

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

end

end Tile.Construction.Intake.Sites



end

-- source: Tile.Construction.Probe.ForwardChain
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ForwardChain

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Prefix.ProbeReader (Label physicalSpell labelSpell)

open Tile.Construction.Probe.StationChain (FLink NonTerm)

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

open Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain

open Tile.Construction.Probe.StationChain

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunCount sourceStartY sourceStoreY storeX)

open Tile.Construction.Prefix.ProbeStationShift (storeBridge returnBridge)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints evenReturnPoints oddReturnPoints)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece thisPoint incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (forkTile stationPiece fork_guide_bond)

theorem station_last (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).getLast? = some (pos 31 1 0, forkTile p s b) := by
  have he : stationPiece p s b =
      (readerPiece p s b ++ startL p s b ++ runL p s b ++ [storeBridge p s b] ++
        termL p s b ++ retA p s b ++ [returnBridge p s b] ++ retB p s b ++
        loL p s b ++ guidePiece p (step s b).2) ++ [(pos 31 1 0, forkTile p s b)] := by
    rw [station_eq]
    simp only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append]
  rw [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]

/-- The final structural station follows the existing checked control translation. -/
theorem lastPair_result_numeric (q : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool)
    (w : List Bool) :
    (step (lastPair (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b w).1
      (lastPair (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b w).2).2 =
      Tile.Construction.Passes.Lift.ProbeState.sourceState
          (Tile.Construction.Probe.Word.prun q (b :: w)).2 := by
  induction w generalizing q b with
  | nil => exact (Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next q b).symm
  | cons b' w ih =>
    change (step (lastPair (step (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b).2 b'
        w).1
      (lastPair (step (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b).2 b' w).2).2 =
        Tile.Construction.Passes.Lift.ProbeState.sourceState
            (Tile.Construction.Probe.Word.prun (Tile.Construction.Prefix.Q6serGen.pdelta q b).2
            (b' :: w)).2
    rw [← Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next q b]
    exact ih (Tile.Construction.Prefix.Q6serGen.pdelta q b).2 b'

theorem lastPair_probeWord (ds : List Bool) (hds : ds ≠ []) :
    (step (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).1
      (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).2).2 =
      .done (Tile.Construction.Probe.Word.decr true ds).2 := by
  have h := lastPair_result_numeric Tile.Construction.Prefix.Q6serGen.pInitial true
      (Tile.Construction.Probe.Word.probeWord ds).tail
  change (step (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).1
      (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).2).2 =
      Tile.Construction.Passes.Lift.ProbeState.sourceState
          (Tile.Construction.Probe.Word.prun Tile.Construction.Prefix.Q6serGen.pInitial
          (Tile.Construction.Probe.Word.probeWord ds)).2 at h
  rw [Tile.Construction.Probe.Word.probe_pass_word ds hds] at h
  have hd (borrow : Bool) : Tile.Construction.Passes.Lift.ProbeState.sourceState
      (Tile.Construction.Prefix.Q6serGen.pDone borrow) = .done borrow := by
    cases borrow <;> rfl
  exact h.trans (hd _)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The source repair preserves every typed shared face other than its terminal reset port. -/
theorem repaired_nonterm_face (t : PhysicalTile 3 Label) (e : Direction 3) (l : Label)
    (hl : t e = some l) (hnt : NonTerm l) :
    Tile.Construction.FrameZero.Probe.repair (physicalSpell t) e = some (labelSpell l) := by
  have hs : physicalSpell t e = some (labelSpell l) := by
    simp only [physicalSpell, hl, Option.map_some]
  by_cases he : e = Tile.Checker.TreeStock.yp
  · subst e
    have hf : Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell t) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨-, p, hp⟩ :=
        Tile.Construction.FrameZero.ProbeSemantics.terminalFork_physicalSpell_iff t |>.mp h
      exact hnt p (Option.some.inj (hl.symm.trans hp))
    simpa only [Tile.Construction.FrameZero.Probe.repair, hf, Bool.false_eq_true, ↓reduceIte] using
        hs
  · unfold Tile.Construction.FrameZero.Probe.repair
    split_ifs
    · simpa only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork, if_neg he] using hs
    · exact hs

theorem probe_pass_nil (c : ReceiverContext code) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : State) :
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s [] = [] :=
  Tile.Construction.Passes.Driver.Driver.passSchedule.eq_1 ..

theorem placed_station_last (c : ReceiverContext code) (v : Position 3)
    (p : Parity) (s : State) (b : Bool) :
    ((stationPiece p s b).map (placedMove c v)).getLast? =
      some (placedMove c v (pos 31 1 0, forkTile p s b)) := by
  rw [List.getLast?_map, station_last]
  rfl

theorem probe_pass_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s (b :: w)).map
          (placedPlacement c v)).getLast? =
    some (placedMove c v (pos 31 1 0,
      forkTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) (lastPair s b w).1
          (lastPair s b w).2)) := by
  induction w generalizing s b with
  | nil =>
    rw [probe_pass_cons, List.map_append, probe_pass_nil, List.map_nil, List.append_nil,
      probe_station_eq, placed_station_last]
    have hz : Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
        p).origin 0) = v := by
      change Position.translate v 0 = v
      funext a
      simp [Position.translate]
    simp only [List.length_nil]
    rw [hz]
    rfl
  | cons b' w ih =>
    rw [probe_pass_cons, List.map_append, List.getLast?_append, ih]
    rfl

end

end Tile.Construction.Probe.ForwardChain



end

-- source: Tile.Construction.Reset.ForwardChain
section

set_option autoImplicit false

namespace Tile.Construction.Reset.ForwardChain

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.History

open Tile.Construction.Prefix.ProbeResetLN (Phase Port points serialTile)

open Tile.Construction.Probe.TailRouteReset (phaseMove outFace inFace inPort outPort)

open Tile.Construction.Prefix.ProbeTailRoutePt (cp nbr_translate)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem finMap_head {α : Type} (n : Nat) (hn : 0 < n) (f : Fin n → α) :
    ((List.finRange n).map f).head? = some (f ⟨0, hn⟩) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
    simp only [List.length_map, List.length_finRange]
    exact hn)]
  simp only [List.getElem_map, List.getElem_finRange]
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem reset_schedule_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side p
        n).map
      (lanePlacement c v)).head? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p 0)) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS, List.map_append,
      List.head?_append]
  have hh : (((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (Move.toPlacement
      (simulator code hcode hseed))).map (lanePlacement c v)).head? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p 0)) := by
    simp only [Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS, List.map_append, List.map_map,
        List.head?_append]
    rw [finMap_head 13 (by omega)]
    rfl
  rw [hh]
  rfl

end

end Tile.Construction.Reset.ForwardChain

namespace Tile.Construction.Reset.ProbeResetSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Prefix.ProbeTailDrivers

noncomputable section

variable {code : CanonicalTargetCode 2}
  {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Reset.ProbeResetSeams



end

-- source: Tile.Construction.Probe.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Receivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Probe.TailOwnPlatform (Inv InstInv inst Absent Owner recv_z10b recv_q6e recv_race55 recv_eq_empty)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn Recv turn_opp)

open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls p5Cls_append)

open Tile.Construction.FrameZero.ProbeTailOwnBase (oddLaunch evenLaunch)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS)

open Tile.Construction.Probe.StationChain (NonTerm)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem repair_mem {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    Tile.Construction.FrameZero.Probe.repair (physicalSpell a) ∈
        Tile.Construction.FrameZero.Probe.stationFamily.stock := by
  unfold Tile.Construction.FrameZero.Probe.stationFamily
      Tile.Construction.Prefix.ProbeFamily.stringFamily
  rw [Tile.Construction.Family.Family.stock_map, Tile.Construction.Family.Family.stock_map]
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)

theorem station_base {y : PhysicalTile 3 String} (hy : y ∈
    Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mpr
  right; right
  apply (Tile.Construction.FrameZero.Core.mem_core_stock y).mpr
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy))))

theorem base_inst_mem_U5 (j : Fin 4) {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock) :
    inst j y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have hT : Tile.Construction.Frames.Frozen.tile j y ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
    rw [Tile.Construction.Probe.TailOwnPlatform.z10b_stock]
    exact Finset.mem_image_of_mem _ hy
  exact Tile.Construction.Intake.Stock.seam_mem_U5 hT

theorem stile_mem_U5 (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    stile j a ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  base_inst_mem_U5 j (station_base (repair_mem ha))

/-- Every typed PROBE spelling is closed. -/
theorem probe_closed (l : Label) : Closed (labelSpell l) :=
  (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped l).2

/-- A seam repair preserves every blank face. -/
theorem seamRepair_none (j : Fin 4) (t : PhysicalTile 3 String)
    (e : Direction 3) (ht : t e = none) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepair j t e = none := by
  have fork_none (p : Bool)
      (h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p e = none) :
      Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p e = none := by
    have he : e ≠ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j := by
      intro heq
      rw [heq, Tile.Construction.FrameZero.ProbeTailOwnFibre.oldFork_output] at h
      cases h
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p e he]
    exact h
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepair
  split_ifs with htrue hfalse
  · exact fork_none true (by simpa only [htrue] using ht)
  · exact fork_none false (by simpa only [hfalse] using ht)
  · exact ht

theorem seamRepairAll_none (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t e = none :=
  seamRepair_none 0 _ e (seamRepair_none 1 _ e (seamRepair_none 3 t e ht))

/-- A blank frame-zero face remains blank in the installed frame. -/
theorem inst_none (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : inst j t (turn j e) = none := by
  apply seamRepairAll_none
  rw [Tile.Construction.FrameZero.ProbeTailOwnFibre.tile_turn, ht]
  rfl

/-- A typed station face other than the terminal reset port keeps its framed closed spelling. -/
theorem stile_face (j : Fin 4) (a : PhysicalTile 3 Label) (d : Direction 3) (l : Label)
    (h : a d = some l) (hnt : NonTerm l) :
    stile j a (turn j d) = some (Tile.Construction.Frames.Frozen.label j (labelSpell l)) :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face j _ d _ (probe_closed l)
    (Tile.Construction.Probe.ForwardChain.repaired_nonterm_face a d l h hnt)

theorem repair_none (t : PhysicalTile 3 String) (d : Direction 3) (h : t d = none) :
    Tile.Construction.FrameZero.Probe.repair t d = none := by
  unfold Tile.Construction.FrameZero.Probe.repair
  split_ifs
  · unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork
    split_ifs with hd
    · subst hd; rw [h]; rfl
    · exact h
  · exact h

/-- A blank typed station face stays blank. -/
theorem stile_none (j : Fin 4) (a : PhysicalTile 3 Label) (d : Direction 3) (h : a d = none) :
    stile j a (turn j d) = none :=
  inst_none j _ d
    (repair_none _ d (by simp only [physicalSpell, h, Option.map_none]))

set_option linter.constructorNameAsVariable false in
/-- **U5 receivers of a framed closed class label.** -/
theorem U5_recv (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hf : ∀ j', Absent (.f j') (Tile.Construction.Frames.Frozen.label j ℓ)) (D : Direction 3)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j ℓ)) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some ℓ ∧ ProbeAlt y ((turn j).symm D) ℓ := by
  obtain ⟨k, hk⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hx
  have hD : D = turn j ((turn j).symm D) := (Equiv.apply_symm_apply _ _).symm
  have hrecv : x ∈ Recv (Inv.family k) (turn j ((turn j).symm D))
      (Tile.Construction.Frames.Frozen.label j ℓ) := by
    rw [← hD]
    exact Tile.Construction.Family.Family.mem_fibre.mpr ⟨hk, hxD⟩
  by_cases ho : Owner k
  · cases k with
    | z10b j' =>
      rw [recv_z10b j' j ℓ hℓ hc] at hrecv
      split_ifs at hrecv with hjj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hrecv
        refine ⟨y, rfl, (Tile.Construction.Family.Family.mem_fibre.mp hy).2, ?_⟩
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem _ ℓ hc y hy with
            h | h | ⟨-, hd, hl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hd, Or.inl hl⟩)
      · exact absurd hrecv (Finset.notMem_empty _)
    | q6e j' =>
      rw [recv_q6e j' j ℓ hℓ hc] at hrecv
      split_ifs at hrecv with hjj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hrecv
        refine ⟨y, rfl, (Tile.Construction.Family.Family.mem_fibre.mp hy).2, ?_⟩
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.q6e_fibre_mem _ ℓ hc y hy with
            h | h | ⟨-, hd, hl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hd, Or.inr hl⟩)
      · exact absurd hrecv (Finset.notMem_empty _)
    | race55 j' =>
      rw [recv_race55 j' j ℓ hℓ hc] at hrecv
      exact absurd hrecv (Finset.notMem_empty _)
    | f j' =>
      rw [recv_eq_empty (hf j')] at hrecv
      exact absurd hrecv (Finset.notMem_empty _)
    | _ => exact (ho : False).elim
  · exact absurd hxD (Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent k ho _
      (p5Cls_append _ _ hc) x hk D)

/-- **Whole-U* receivers of a framed closed class label**, given one U5 producer. -/
theorem star_recv (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hf : ∀ j', Absent (.f j') (Tile.Construction.Frames.Frozen.label j ℓ))
        (hH : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head ℓ)
    (y0 : PhysicalTile 3 String)
        (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3) (hy0l : y0 dy = some (Tile.Construction.Frames.Frozen.label j ℓ))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j ℓ)) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some ℓ ∧ ProbeAlt y ((turn j).symm D) ℓ := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff x).mp hx with
      ⟨hold, _⟩ | hnew
  · exact U5_recv j ℓ hℓ hc hf D x hold hxD
  · exact absurd hxD (Tile.Construction.Prefix.WorkingResetContact.N_no_head hH j y0 hy0 dy hy0l x
      hnew D)

theorem closed_ne_side0 {ℓ : String} (hℓ : Closed ℓ) (m : String) : ℓ ≠ m ++ "#side0" := by
  intro h
  have h1 : (m ++ "#side0").toList.getLast? = some ']' := h ▸ hℓ
  have h2 : Tile.Construction.Family.ProbeTailOwnStrings.lastChar (m ++ "#side0") = some '0' := by
    rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; rfl
  exact absurd (h1.symm.trans h2) (by decide)

theorem label_ne_side0 (l : Label) (m : String) : labelSpell l ≠ m ++ "#side0" :=
  closed_ne_side0 (probe_closed l) m

/-- A frame-zero station tile is the repaired spelling of a typed station role. -/
theorem station_typed {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    ∃ a ∈ TS, y = Tile.Construction.FrameZero.Probe.repair (physicalSpell a) := by
  unfold Tile.Construction.FrameZero.Probe.stationFamily
      Tile.Construction.Prefix.ProbeFamily.stringFamily at hy
  rw [Tile.Construction.Family.Family.stock_map, Tile.Construction.Family.Family.stock_map] at hy
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨a, ha, rfl⟩

/-- A repaired station face carrying a closed spelling is the plain spelling of the typed face. -/
theorem repair_closed_face (a : PhysicalTile 3 Label) (d : Direction 3) (m : String)
    (hm : ∀ m0, m ≠ m0 ++ "#side0")
    (h : Tile.Construction.FrameZero.Probe.repair (physicalSpell a) d = some m) :
    ∃ l, a d = some l ∧ labelSpell l = m := by
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨m0, -, rfl⟩
  · exact Option.map_eq_some_iff.mp h'
  · exact absurd rfl (hm m0)

/-- **Station pullback at a typed PROBE label.** -/
theorem station_pull {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) {d : Direction 3} {l : Label}
    (hd : y d = some (labelSpell l)) :
    ∃ a ∈ TS, y = Tile.Construction.FrameZero.Probe.repair (physicalSpell a) ∧ a d = some l := by
  obtain ⟨a, ha, rfl⟩ := station_typed hy
  obtain ⟨l', hl', he⟩ := repair_closed_face a d _ (label_ne_side0 l) hd
  have := Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective he
  subst this
  exact ⟨a, ha, rfl, hl'⟩

/-- **Reset pullback**: a frame-zero reset tile is a retained typed role, with its typed port. -/
theorem reset_pull {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) {d : Direction 3} {m : String}
    (hd : y d = some m) :
    ∃ r, Tile.Construction.FrameZero.Probe.keepReset r = true ∧ y =
        Tile.Construction.Prefix.ProbeResetLN.faces r ∧
      ∃ g, Tile.Construction.Prefix.ProbeResetLN.typedFaces r d = some g ∧
        Tile.Construction.Prefix.ProbeResetLN.spell g = m := by
  obtain ⟨r, hk, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock y).mp hy
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨r, hk, rfl, g, hg, he⟩

/-- **Whole-U* receivers of a framed typed PROBE label.** -/
theorem station_recv (j : Fin 4) (l : Label)
    (y0 : PhysicalTile 3 String)
        (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3) (hy0l : y0 dy = some (Tile.Construction.Frames.Frozen.label j
        (labelSpell l)))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j (labelSpell l))) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some (labelSpell l) ∧
      ProbeAlt y ((turn j).symm D) (labelSpell l) :=
  star_recv j _ (probe_closed l) (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)
    (fun j' => Tile.Construction.Family.FProbe.probe_absent j' j l)
        (Tile.Construction.Passes.Delay.DepositPrefixForeign.probe_label_head l)
    y0 hy0 dy hy0l D x hx hxD

end Tile.Construction.Probe.Receivers



end

-- source: Tile.Construction.Intake.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ForwardBoundaries

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Chain.Render

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT headA exitT)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2}

end

end Tile.Construction.Intake.ForwardBoundaries

namespace Tile.Construction.Intake.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Prefix.ProbeState (State step)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A genuine context row ends in the continue or terminal state prescribed by its height. -/
theorem context_row_done (c : ReceiverContext code) (k : Nat) (hk : k ≤ c.height) :
    (step (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
      (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2).2 =
      if k < c.height then .done false else .done true := by
  have hne : Tile.Construction.Probe.Word.rowWord c.fields.ds k ≠ [] := by
    intro he
    have hl := Tile.Construction.Probe.Word.rowWord_length c.fields.ds k
    rw [he] at hl
    exact c.fields.digits_nonempty (List.length_eq_zero_iff.mp hl.symm)
  have h := Tile.Construction.Probe.ForwardChain.lastPair_probeWord
      (Tile.Construction.Probe.Word.rowWord c.fields.ds k) hne
  change (step (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2).2 = _ at h
  have hv := Tile.Construction.Probe.Word.rowWord_val c.fields.ds k (by
    rw [Tile.Construction.Intake.Sites.height_val c]
    exact hk)
  rw [Tile.Construction.Intake.Sites.height_val c] at hv
  by_cases hlt : k < c.height
  · rw [if_pos hlt]
    have hb : (Tile.Construction.Probe.Word.decr true (Tile.Construction.Probe.Word.rowWord
        c.fields.ds k)).2 = false := by
      cases hb : (Tile.Construction.Probe.Word.decr true
          (Tile.Construction.Probe.Word.rowWord c.fields.ds k)).2
      · rfl
      · have hz := (Tile.Construction.Probe.Word.borrow_iff_zero _).mp hb
        omega
    exact h.trans (congrArg State.done hb)
  · rw [if_neg hlt]
    have hb : (Tile.Construction.Probe.Word.decr true (Tile.Construction.Probe.Word.rowWord
        c.fields.ds k)).2 = true :=
      (Tile.Construction.Probe.Word.borrow_iff_zero _).mpr (by omega)
    exact h.trans (congrArg State.done hb)

theorem context_probe_last (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    (c.probeMoves hcode hseed row).getLast? = some (probeLast c row.val) := by
  rw [context_probe_eq]
  have he : c.probeWord row.val = true :: (c.probeWord row.val).tail := rfl
  rw [he, Tile.Construction.Probe.ForwardChain.probe_pass_last]
  rfl

theorem context_reset_eq (c : ReceiverContext code) (row : Fin c.height) :
    c.resetMoves hcode hseed row =
      (Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side
        (Tile.Construction.Probe.RowFrame.rowParity row.val)
            (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length).map
          (Tile.Construction.Reset.ForwardChain.lanePlacement c
            (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)) := by
  unfold ReceiverContext.resetMoves Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS
  rw [List.map_map]
  rfl

theorem context_reset_head (c : ReceiverContext code) (row : Fin c.height) :
    (c.resetMoves hcode hseed row).head? = some (resetFirst c row.val) := by
  rw [context_reset_eq, Tile.Construction.Reset.ForwardChain.reset_schedule_head]
  rfl

/-- The terminal row's actual exit is the first APEX site and full tile. -/
theorem apex_zero_eq (c : ReceiverContext code) :
    (ReceiverRole.apex 0 : ReceiverRole hcode hseed c).move =
      (c.place (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds
          c.height)
        (Tile.Checker.TreeStock.pos 31 2 0)),
        Tile.Construction.Intake.TailConcrete.apexTile c.side
          (Tile.Construction.Prefix.ProbeTailDrivers.bitOf
              (Tile.Construction.Probe.RowFrame.rowParity c.height)) 0) := by
  apply Prod.ext
  · rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane]
    congr 1
    have hCnat : c.C + 2 = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
      change receiverC code.tiles.length + 2 = _
      unfold receiverC
      exact Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
    have hC : (c.C : Int) + 2 = Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
      unfold Tile.Construction.Chain.RetentionHome.Lz
      exact_mod_cast hCnat
    have hH : (c.height : Int) = Tile.Construction.Chain.RetentionHome.hz code.tiles.length := by
      change (receiverHeight code.tiles.length : Int) = _
      rw [Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
      rfl
    have hN := Tile.Construction.Probe.RowFrame.tail_length_of_coupling c.M c.fields.ds
        c.fields.probe_length c.height
    funext a
    fin_cases a <;> simp [Tile.Construction.Probe.RowFrame.rowOffset, Position.translate_apply,
      Tile.Checker.TreeStock.pos, Tile.Construction.Intake.TailConcrete.apexOff,
          hN] <;> push_cast <;> omega
  · rfl

end

end Tile.Construction.Intake.Parents



end

-- source: Tile.Construction.Probe.Contact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Probe.Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Probe.TailOwnPlatform (inst)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn turn_opp)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS inF face_cases rs_face IsRS Out)

open Tile.Construction.Probe.ResetFaces (rIn sendFace)

open Tile.Construction.Probe.Receivers (stile rtile ProbeAlt)

open Tile.Construction.Probe.StationChain (NonTerm)

open Tile.Construction.Probe.TailRouteReset (ne_opposite)

open Tile.Construction.Prefix.ProbeResetLN (Role Port typedFaces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem yp_ne_ym : (yp : Direction 3) ≠ ym := by decide

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (spellTile TW sealInF sealOuts)

open Tile.Construction.Prefix.SealReceivers (frameRole cr ChainChild)

open Tile.Construction.Family.OwnedFrame (turnJ)

end Tile.Construction.Probe.Contact



end

-- source: Tile.Construction.Orientation.Probe
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Probe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell)

open Tile.Construction.Probe.StationFaces (TS inF)

open Tile.Construction.Probe.ResetFaces (rIn)

open Tile.Construction.Probe.Receivers (stile rtile)

open Tile.Construction.Probe.Contact (StationChild ResetChild TerminalPort)

open Tile.Construction.Prefix.ProbeResetLN (Role)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- A decoded input label is never the terminal reset port. -/
theorem nonterm_of_decoded {f : Direction 3} {l : Label} {x : PhysicalTile 3 Label}
    (hd : Tile.Construction.Probe.TailRouteProbeDecoder.D f l = some x) :
    Tile.Construction.Probe.StationChain.NonTerm l := by
  intro q h
  subst h
  exact Tile.Construction.Probe.StationFaces.rs_not_decoded (l := .resetStart q .terminalKey)
      trivial hd

end Tile.Construction.Orientation.Probe



end

-- source: Tile.Construction.Probe.Terminal
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (seamLabel outputDir)

open Tile.Construction.Probe.TailOwnPlatform (Inv inst Owner)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn installed mem_installed_cases)

open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS)

open Tile.Construction.Probe.Receivers (stile)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- **The installed terminal fork is the seam fork.** -/
theorem terminal_stile (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) {q : Bool}
    (hq : a yp = some (.resetStart q .terminalKey)) :
    stile j a = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q := by
  obtain ⟨⟨⟨p, s, b⟩, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ha
  by_cases hk : k = Tile.Construction.FrameZero.ProbeSemantics.finalForkIndex p s b
  · subst hk
    have hf := Tile.Construction.FrameZero.ProbeSemantics.stationTile_finalFork p s b
    change Tile.Construction.Prefix.ProbeFamily.stationTile _ yp = _ at hq
    rw [hf, Tile.Construction.FrameZero.ProbeSemantics.fork_reset_port] at hq
    have hq' := Option.some.inj hq
    injection hq' with hpq hkey
    subst hpq
    have hdone := (Tile.Construction.FrameZero.ProbeSemantics.resetKey_eq_terminalKey_iff _).mp hkey
    change inst j (Tile.Construction.FrameZero.Probe.repair
      (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationTile _))) = _
    rw [hf, Tile.Construction.FrameZero.Probe.repair,
      if_pos ((Tile.Construction.FrameZero.ProbeSemantics.terminalFork_finalFork_iff p s b).mpr
          hdone),
      P5StructuralForkIdentity.terminal_fork_physical _ _ _ hdone]
    exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p
  · exfalso
    have hlt : k.val < (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b).length := by
      have hjlt := k.isLt
      change k.val < (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b ++
        [(Tile.Checker.TreeStock.pos 31 1 0, Tile.Construction.Prefix.ProbeStation.forkTile p s
            b)]).length at hjlt
      have hval : k.val ≠ (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b).length :=
        fun h => hk (Fin.ext h)
      simp only [List.length_append, List.length_singleton] at hjlt
      omega
    have heq : (Tile.Construction.Prefix.ProbeStation.stationPiece p s b)[k.val]'k.isLt =
        (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b)[k.val]'hlt :=
      List.getElem_append_left (as := Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s
          b)
        (bs := [(Tile.Checker.TreeStock.pos 31 1 0, Tile.Construction.Prefix.ProbeStation.forkTile p
            s b)]) hlt
    apply Tile.Construction.FrameZero.ProbeSemantics.stationPrefix_yp_ne_resetStart p s b _
      (List.getElem_mem hlt) q .terminalKey
    change ((Tile.Construction.Prefix.ProbeStation.stationPiece p s b)[k.val]'k.isLt).2 yp = _ at hq
    rw [heq] at hq
    exact hq

theorem side_add (j : Fin 4) : j + 2 + 2 = j := by
  revert j
  decide

/-- The seam fork of frame `j` sends `seamLabel (j+2) q` on `outputDir j`. -/
theorem seamFork_output (j : Fin 4) (q : Bool) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q (outputDir j) =
        some (seamLabel (j + 2) q) := by
  have h := (Tile.Construction.FrameZero.ApexSeamRepair.seamFork_bonds_apexHead (j + 2) q).1
  rw [side_add] at h
  exact h

end Tile.Construction.Probe.Terminal



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

/-- The inherited HEAD witness of a receiver successor (a successor never re-enters the
initial Q6 role). -/
theorem receiver_rootBound (context : ReceiverContext code)
    (before after : ReceiverRole hcode hseed context)
    (hs : (prevOf T c hc p hp).source = .receiver context before)
    (edge : ReceiverEdge before after) :
    (AuthSource.receiver context after : AuthSource code hcode hseed).RootBound history c := by
  have hroot := (prevOf T c hc p hp).root_bound
  rw [hs] at hroot
  obtain ⟨⟨head, href, hle, hhp, hht⟩, -⟩ := hroot
  refine ⟨⟨head, href, le_trans hle (le_of_lt hp), hhp, hht⟩, ?_⟩
  cases edge with
  | q6 c' i j next =>
    intro _ hj
    exact absurd (hj ▸ next) (by omega)
  | q6Column c' d i j column last first =>
    intro hd _
    exact absurd (hd ▸ column) (by omega)
  | _ => trivial

include hpar in
/-- **Receiver source-lift half.** Every receiver successor of the parent's registered role
whose move is the actual node admits `c`. -/
theorem receiver_lift (context : ReceiverContext code)
    (before after : ReceiverRole hcode hseed context)
    (hs : (prevOf T c hc p hp).source = .receiver context before)
    (edge : ReceiverEdge before after)
    (node : after.move = ((history.placement c).position, (history.placement c).tile)) :
    Admitted raw c (prevOf T c hc) := by
  apply admit_birth raw c p hp (prevOf T c hc) hpar (.receiver context after) node trivial
    (receiver_rootBound T c hc p hp context before after hs edge) trivial
  · rw [hs]
    exact AuthSourceEdge.receiver context before after edge
  · intro d h
    cases h

include hpar in
/-- **Receiver interior registration.** A birth whose parent is registered as a receiver role
with the receiver contact is admitted. -/
theorem receiver_interior (context : ReceiverContext code)
    (before : ReceiverRole hcode hseed context)
    (hs : (prevOf T c hc p hp).source = .receiver context before)
    (contact : ReceiverContact context before) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨hq, hstock, hbond, hfree⟩ := birth_contact T c hc p hp hpar
  rw [hs] at hq hbond hfree
  change (history.placement c).position = nbr before.move.1 _ at hq
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw before.move.2
      _ _ at hbond
  rcases contact _ _ hstock hbond with hblk | ⟨after, edge, hmove⟩
  · rw [← hq] at hblk
    exact absurd hblk hfree
  · rw [← hq] at hmove
    exact receiver_lift T c hc p hp hpar context before after hs edge hmove

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Chain.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA WalkRel NodeRel EntryBlocked chainBlockers routeA pmA)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem place_nbr (context : ReceiverContext code) (p : Position 3) (d : Direction 3) :
    nbr (context.place p) (turnJ context.turn d) = context.place (nbr p d) :=
  (Tile.Construction.Intake.Chain.place_step context p d).symm

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Chain.Registration



end

-- source: Tile.Construction.Probe.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Label Parity rawTile readerPos readerPiece labelSpell)

open Tile.Construction.Prefix.ProbeStation (stationPiece forkTile)

open Tile.Construction.Probe.StationChain (TMove FLink)

open Tile.Construction.Probe.StationFaces (inF)

open Tile.Construction.Probe.Receivers (stile)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Probe.TailRouteProbeDecoder (D)

open Tile.Construction.Intake.Parents (probeLast resetFirst context_row_done context_probe_eq context_probe_head context_probe_last context_reset_head apex_zero_eq)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem typedPass_mem_station (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : State) (w : List Bool) (a : TMove)
    (ha : a ∈ typedPass (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s w) :
    ∃ t ∈ (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS side p).stations s w,
      ∃ m ∈ stationPiece (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) t.1 t.2.1,
        a = translateMove (pitch t.2.2.length) m := by
  induction w generalizing s with
  | nil => simp [typedPass] at ha
  | cons b w ih =>
    rw [typedPass, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨m, hm, he⟩ := List.mem_map.mp ha
      exact ⟨(s,b,w), List.mem_cons_self, m, hm, he.symm⟩
    · obtain ⟨t, ht, m, hm, he⟩ := ih (step s b).2 ha
      exact ⟨t, List.mem_cons_of_mem _ ht, m, hm, he⟩

theorem get_localAt (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    (c.probeMoves hcode hseed row).get i = install c (localAt c row i) := by
  have h := congrArg (fun l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove =>
      l[i.val]?)
    (probeMoves_eq (hcode := hcode) (hseed := hseed) c row)
  rw [List.getElem?_eq_getElem i.isLt, List.getElem?_map,
    List.getElem?_eq_getElem (show i.val < (typedRow c row).length by
      rw [←probe_length (hcode := hcode) (hseed := hseed) c row]; exact i.isLt)] at h
  exact Option.some.inj h

theorem localAt_station (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    ∃ t ∈ (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
        (Tile.Construction.Probe.RowFrame.rowParity row.val)).stations .head (c.probeWord row.val),
      ∃ m ∈ stationPiece (Tile.Construction.Prefix.ProbeTailDrivers.bitOf
          (Tile.Construction.Probe.RowFrame.rowParity row.val))
          t.1 t.2.1,
        localAt c row i =
          translateMove (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
            (translateMove (pitch t.2.2.length) m) := by
  have hm : localAt c row i ∈ typedRow c row := List.get_mem _ _
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  obtain ⟨t, ht, m, hm, hm'⟩ :=
    typedPass_mem_station c.side (Tile.Construction.Probe.RowFrame.rowParity row.val)
      .head (c.probeWord row.val) a ha
  exact ⟨t, ht, m, hm, he.symm.trans (congrArg
    (translateMove (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)) hm')⟩

theorem localAt_mem_TS (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    (localAt c row i).2 ∈ Tile.Construction.Probe.StationFaces.TS := by
  obtain ⟨t, ht, m, hm, he⟩ := localAt_station c row i
  rw [he]
  exact Tile.Construction.FrameZero.ProbeTailRouteProbeChain.mem_TS _ _ _ m hm

theorem probe_cut_mem_Blk (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) (q : Position 3)
    (hq : q ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS c.side c.C c.M c.fields.ds
        row.val).cutOccupied
      .head true (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val)) :
    c.place q ∈ (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change c.place q ∈ (Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs hcode hseed
    (.receiver c (.probe row))).map Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need.position
  unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.receiverNeeds
  exact List.mem_map.mpr ⟨⟨.cut,c.place q⟩,
    List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩, rfl⟩

theorem offset_stations_string (D : Tile.Construction.Passes.Driver.Driver 3 String)
    (v : Position 3)
    (s : D.State) (w : List Bool) :
    (D.offset v).stations s w = D.stations s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    simpa only [Tile.Construction.Passes.Driver.Driver.stations_cons,
        Tile.Construction.Passes.Driver.Driver.offset] using
      congrArg (fun tail => (s,b,w) :: tail) (ih (D.step s b))

theorem carried_mem_cutOccupied (D : Tile.Construction.Passes.Driver.Driver 3 String)
    (s : D.State) (b : Bool) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s (b :: w)) (q : Position 3)
    (hq : q ∈ D.carried t.1 t.2.1 t.2.2.isEmpty) :
    Position.translate (D.origin t.2.2.length) q ∈ D.cutOccupied s b w :=
  Finset.mem_union_left _ (Tile.Construction.Passes.Declared.mem_listUnion.mpr
    ⟨t, ht, Finset.mem_image_of_mem _ hq⟩)

theorem row_guard_mem (c : ReceiverContext code) (row : Fin (c.height + 1))
    (t : State × Bool × List Bool)
    (ht : t ∈ (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
      (Tile.Construction.Probe.RowFrame.rowParity row.val)).stations .head (c.probeWord row.val))
    (q : Position 3)
    (hq : q ∈ ({Tile.Construction.Passes.Lift.TypedDriver.readGuard t.2.1,
      Tile.Construction.Passes.Lift.TypedDriver.exitGuard t.2.2.isEmpty} : Finset (Position 3))) :
    Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate (pitch t.2.2.length) q) ∈
        (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS c.side c.C c.M c.fields.ds
            row.val).cutOccupied
          .head true (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val) := by
  let D := Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
      (Tile.Construction.Probe.RowFrame.rowParity row.val)
  let v := Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val
  have ht' : t ∈ (D.offset v).stations .head
      (true :: Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val) := by
    have hs := offset_stations_string
      (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
          (Tile.Construction.Probe.RowFrame.rowParity row.val)) v State.head
      (true :: Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val)
    exact hs.symm ▸ ht
  have hcar : Position.translate v q ∈
      (D.offset v).carried t.1 t.2.1 t.2.2.isEmpty := by
    change Position.translate v q ∈
      (D.carried t.1 t.2.1 t.2.2.isEmpty).image (Position.translate v)
    exact Finset.mem_image_of_mem _ hq
  have hg := carried_mem_cutOccupied (D.offset v) .head true
    (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val) t ht' (Position.translate v q)
        hcar
  rw [Tile.Construction.Passes.Driver.Driver.offset_origin] at hg
  change Position.translate (D.origin t.2.2.length) (Position.translate v q) ∈ _ at hg
  rw [← pitch_eq_origin c.side (Tile.Construction.Probe.RowFrame.rowParity row.val) t.2.2.length,
    Tile.Construction.Passes.Driver.translate_comm] at hg
  exact hg

open Tile.Construction.Prefix.ProbeStore (tile2)

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (startL runL termL retA retB loL)

open Tile.Construction.Prefix.ProbeGuide (guidePiece)

theorem tile2_support (a : Direction 3) (x : Label) (b : Direction 3) (y : Label) :
    TwoFaces (tile2 a x b y) := by
  refine ⟨a, b, ?_⟩
  intro d hd
  by_cases ha : d = a
  · exact Or.inl ha
  · by_cases hb : d = b
    · exact Or.inr hb
    · exact False.elim (hd (by simp only [tile2, ha, hb, ↓reduceIte]))

theorem reader_two (p : Bool) (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.ProbeReader.ReaderRole) (hr : r ≠ .en) :
    TwoFaces (rawTile p s b r) := by
  cases r with
  | en => exact (hr rfl).elim
  | _ => exact tile2_support _ _ _ _

theorem reader_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ readerPiece p s b) :
    TwoFaces m.2 ∨ m = (readerPos b .en, rawTile p s b .en) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  by_cases he : r = .en
  · subst r
    exact Or.inr rfl
  · exact Or.inl (reader_two p s b r he)

theorem start_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ startL p s b) : TwoFaces m.2 := by
  cases p
  · simp only [startL, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact tile2_support _ _ _ _
  · simp only [startL, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact tile2_support _ _ _ _

theorem run_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ runL p s b) : TwoFaces m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  exact tile2_support _ _ _ _

theorem term_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ termL p s b) : TwoFaces m.2 := by
  cases p
  · simp only [termL, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      exact tile2_support _ _ _ _
  · simp only [termL, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact tile2_support _ _ _ _

theorem retA_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ retA p s b) : TwoFaces m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  exact tile2_support _ _ _ _

theorem retB_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ retB p s b) : TwoFaces m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  exact tile2_support _ _ _ _

theorem lo_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ loL p s b) : TwoFaces m.2 := by
  cases p
  · simp only [loL, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact tile2_support _ _ _ _
  · simp only [loL, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    subst m
    exact tile2_support _ _ _ _

theorem guide_support (p : Bool) (s : State)
    (m : TMove) (hm : m ∈ guidePiece p s) : TwoFaces m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Probe.TailRouteProbeDecoder.guide_eq]
  exact tile2_support _ _ _ _

theorem station_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ stationPiece p s b) :
    TwoFaces m.2 ∨
      m = (readerPos b .en, rawTile p s b .en) ∨
      m = (pos 31 1 0, forkTile p s b) := by
  simp only [Tile.Construction.FrameZero.ProbeTailRouteProbeChain.station_eq, List.mem_append,
      List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with hr | hs | hu | rfl | ht | ha | rfl | hb | hl | hg | rfl
  · rcases reader_support p s b m hr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inl (start_support p s b m hs)
  · exact Or.inl (run_support p s b m hu)
  · exact Or.inl (tile2_support _ _ _ _)
  · exact Or.inl (term_support p s b m ht)
  · exact Or.inl (retA_support p s b m ha)
  · exact Or.inl (tile2_support _ _ _ _)
  · exact Or.inl (retB_support p s b m hb)
  · exact Or.inl (lo_support p s b m hl)
  · exact Or.inl (guide_support p (step s b).2 m hg)
  · exact Or.inr (Or.inr rfl)

theorem two_noninput_unique {t : PhysicalTile 3 Label} (ht : TwoFaces t)
    {input e f : Direction 3}
    (hi : t input ≠ none) (he : t e ≠ none) (hf : t f ≠ none)
    (hei : e ≠ input) (hfi : f ≠ input) : e = f := by
  obtain ⟨u, v, cover⟩ := ht
  have h1 := cover input hi
  have h2 := cover e he
  have h3 := cover f hf
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> aesop

theorem en_inF (p : Bool) (s : State) (b : Bool) :
    inF (rawTile p s b .en) = xm := by
  have hm : (readerPos b .en, rawTile p s b .en) ∈ stationPiece p s b := by
    rw [Tile.Construction.FrameZero.ProbeTailRouteProbeChain.station_eq]
    exact List.mem_append_left _ (by simp [readerPiece])
  have hs := Tile.Construction.FrameZero.ProbeTailRouteProbeChain.mem_TS p s b _ hm
  exact (Tile.Construction.Probe.StationFaces.decoded_eq hs
    (show rawTile p s b .en xm = some (.north (.cp p s)) from rfl)
    (show D xm (.north (.cp p s)) = some (rawTile p s b .en) from rfl)).symm

theorem fork_inF (p : Bool) (s : State) (b : Bool) :
    inF (forkTile p s b) = xm := by
  have hm : (pos 31 1 0, forkTile p s b) ∈ stationPiece p s b := by
    unfold stationPiece
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hs := Tile.Construction.FrameZero.ProbeTailRouteProbeChain.mem_TS p s b _ hm
  exact (Tile.Construction.Probe.StationFaces.decoded_eq hs
    (show forkTile p s b xm = some (.guide p (step s b).2 .fork) from rfl)
    (show D xm (.guide p (step s b).2 .fork) = some (forkTile p s b) from rfl)).symm

theorem wrong_read_neighbour (b : Bool) :
    nbr (pos 2 1 0) (if b then ym else yp) = Tile.Construction.Passes.Lift.TypedDriver.readGuard
        b := by
  cases b <;> funext a <;> fin_cases a <;> rfl

theorem wrong_fork_neighbour (final : Bool) :
    nbr (pos 31 1 0) (if final then zp else yp) =
        Tile.Construction.Passes.Lift.TypedDriver.exitGuard final := by
  cases final <;> funext a <;> fin_cases a <;> rfl

theorem guarded_en_output (p : Bool) (s : State) (b : Bool)
    (e : Direction 3) (he : rawTile p s b .en e ≠ none) (hne : e ≠ xm)
    (hg : nbr (readerPos b .en) e ≠ Tile.Construction.Passes.Lift.TypedDriver.readGuard b) :
    e = (if b then yp else ym) := by
  have hm : e = ym ∨ e = yp := by
    by_cases h1 : e = ym
    · exact Or.inl h1
    · right
      by_contra h2
      exact he (by simp [rawTile, hne, h1, h2])
  rcases hm with h | h
  · subst e
    cases b
    · rfl
    · exact (hg (wrong_read_neighbour true)).elim
  · subst e
    cases b
    · exact (hg (wrong_read_neighbour false)).elim
    · rfl

theorem guarded_fork_output (p : Bool) (s : State) (b final : Bool)
    (e : Direction 3) (he : forkTile p s b e ≠ none) (hne : e ≠ xm)
    (hg : nbr (pos 31 1 0) e ≠ Tile.Construction.Passes.Lift.TypedDriver.exitGuard final) :
    e = (if final then yp else zp) := by
  have hm : e = zp ∨ e = yp := by
    by_cases h1 : e = zp
    · exact Or.inl h1
    · right
      by_contra h2
      exact he (by simp [forkTile, hne, h1, h2])
  rcases hm with h | h
  · subst e
    cases final
    · rfl
    · exact (hg (wrong_fork_neighbour true)).elim
  · subst e
    cases final
    · exact (hg (wrong_fork_neighbour false)).elim
    · rfl

theorem station_outputs_unique (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ stationPiece p s b) (final : Bool)
    (e f : Direction 3)
    (he : m.2 e ≠ none) (hf : m.2 f ≠ none)
    (hei : e ≠ inF m.2) (hfi : f ≠ inF m.2)
    (her : nbr m.1 e ≠ Tile.Construction.Passes.Lift.TypedDriver.readGuard b)
    (hfr : nbr m.1 f ≠ Tile.Construction.Passes.Lift.TypedDriver.readGuard b)
    (hex : nbr m.1 e ≠ Tile.Construction.Passes.Lift.TypedDriver.exitGuard final)
    (hfx : nbr m.1 f ≠ Tile.Construction.Passes.Lift.TypedDriver.exitGuard final) : e = f := by
  rcases station_support p s b m hm with ht | rfl | rfl
  · have hs := Tile.Construction.FrameZero.ProbeTailRouteProbeChain.mem_TS p s b m hm
    obtain ⟨l, hl, _⟩ := Tile.Construction.Probe.StationFaces.in_face hs
    exact two_noninput_unique ht (by simp [hl]) he hf hei hfi
  · have hei' : e ≠ xm := by simpa only [en_inF] using hei
    have hfi' : f ≠ xm := by simpa only [en_inF] using hfi
    exact (guarded_en_output p s b e he hei' her).trans
      (guarded_en_output p s b f hf hfi' hfr).symm
  · have hei' : e ≠ xm := by simpa only [fork_inF] using hei
    have hfi' : f ≠ xm := by simpa only [fork_inF] using hfi
    exact (guarded_fork_output p s b final e he hei' hex).trans
      (guarded_fork_output p s b final f hf hfi' hfx).symm

theorem star_decoded_receiver (j : Fin 4) (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hdec : D d l = some v)
    (producer : PhysicalTile 3 String)
    (hp : producer ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (f : Direction 3)
    (hf : producer f = some (Tile.Construction.Frames.Frozen.label j (labelSpell l)))
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hd : x (turn j d) = some (Tile.Construction.Frames.Frozen.label j (labelSpell l))) :
    x = stile j v := by
  obtain ⟨y, rfl, hy, halt⟩ := Tile.Construction.Probe.Receivers.station_recv j l producer hp f hf
    (turn j d) x hx hd
  simp only [Equiv.symm_apply_apply] at hy halt
  rcases halt with hs | hr | ⟨hd, hl⟩
  · obtain ⟨a, ha, rfl, had⟩ := Tile.Construction.Probe.Receivers.station_pull hs hy
    rcases Tile.Construction.Probe.TailRouteProbeDecoder.D_ok a ha d l had with hn | haD
    · rw [hdec] at hn
      cases hn
    · have hav : a = v := Option.some.inj (haD.symm.trans hdec)
      rw [hav]
      rfl
  · exact (Tile.Construction.Probe.TailProbeUnion.reset_no_decoded_face d l v hdec y
      (Tile.Construction.FrameZero.Probe.reset_stock_subset hr) hy).elim
  · subst d
    rcases hl with hl | hl
    · have hl' : l = .north (.lo false .head 3) :=
        Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective hl
      subst l
      exact (Tile.Construction.Probe.TailProbeUnion.decoded_lo3_zp_false false .head v hdec).elim
    · have hl' : l = .north (.lo true .head 3) :=
        Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective hl
      subst l
      exact (Tile.Construction.Probe.TailProbeUnion.decoded_lo3_zp_false true .head v hdec).elim

theorem star_decoded_output (j : Fin 4) (a : PhysicalTile 3 Label)
    (ha : a ∈ Tile.Construction.Probe.StationFaces.TS) (e : Direction 3) (l : Label)
    (hae : a e = some l) (v : PhysicalTile 3 Label)
    (hdec : D e.opposite l = some v)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (stile j a) x (turn j e)) :
    x = stile j v := by
  obtain ⟨g, hag, hxg⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have ht := Tile.Construction.Probe.Receivers.stile_face j a e l hae
    (Tile.Construction.Orientation.Probe.nonterm_of_decoded hdec)
  have hgl : g = Tile.Construction.Frames.Frozen.label j (labelSpell l) :=
    Option.some.inj (hag.symm.trans ht)
  subst g
  apply star_decoded_receiver j e.opposite l v hdec (stile j a)
    (Tile.Construction.Probe.Receivers.stile_mem_U5 j ha) (turn j e) ht x hx
  simpa only [Tile.Construction.FrameZero.ProbeTailOwnFibre.turn_opp] using hxg

theorem star_continue_receiver (j : Fin 4) (q : Bool)
    (producer : PhysicalTile 3 String)
    (hp : producer ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
        (f : Direction 3)
    (hf : producer f =
      some (Tile.Construction.Frames.Frozen.label j (labelSpell (.resetStart q .continueKey))))
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hd : x (turn j ym) =
      some (Tile.Construction.Frames.Frozen.label j (labelSpell (.resetStart q .continueKey)))) :
    x = Tile.Construction.Probe.Receivers.rtile j
      (.serial q .tail ⟨0, Tile.Construction.Probe.TailRouteReset.phase_length_pos .tail⟩) := by
  obtain ⟨y, rfl, hy, halt⟩ := Tile.Construction.Probe.Receivers.station_recv j
    (.resetStart q .continueKey) producer hp f hf (turn j ym) x hx hd
  simp only [Equiv.symm_apply_apply] at hy halt
  rcases halt with hs | hr | ⟨hd, hl⟩
  · obtain ⟨a, ha, rfl, had⟩ := Tile.Construction.Probe.Receivers.station_pull hs hy
    have hbad := Tile.Construction.Probe.StationFaces.rs_face ha had
      (show Tile.Construction.Probe.StationFaces.IsRS (.resetStart q .continueKey) from trivial)
    exact (Tile.Construction.Probe.Contact.yp_ne_ym hbad.symm).elim
  · obtain ⟨r, hk, rfl, g, hg, hspell⟩ := Tile.Construction.Probe.Receivers.reset_pull hr hy
    have hge : g = .continueIn q := Tile.Construction.Probe.TailSpellReflectReset.spell_injective
      (hspell.trans (Tile.Construction.Probe.TailProbeUnionGrammar.continue_alias q).symm)
    subst g
    have hmem : Tile.Construction.Prefix.ProbeResetLN.typedFaces r ∈
        Tile.Construction.Probe.TailRouteReset.stockT :=
      Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    have hdec : Tile.Construction.Probe.TailRouteReset.DR ym (.continueIn q) =
        some (Tile.Construction.Probe.TailRouteReset.firstTile q .tail) :=
      Tile.Construction.Probe.TailRouteReset.DR_in q .tail
        ⟨0, Tile.Construction.Probe.TailRouteReset.phase_length_pos .tail⟩
    rcases Tile.Construction.Probe.TailRouteReset.DR_ok _ hmem ym (.continueIn q) hg with hn | hrD
    · rw [hdec] at hn
      cases hn
    · have ht : Tile.Construction.Prefix.ProbeResetLN.typedFaces r =
          Tile.Construction.Probe.TailRouteReset.firstTile q .tail :=
        Option.some.inj (hrD.symm.trans hdec)
      change Tile.Construction.Probe.TailOwnPlatform.inst j
        (fun e => (Tile.Construction.Prefix.ProbeResetLN.typedFaces r e).map
          Tile.Construction.Prefix.ProbeResetLN.spell) =
        Tile.Construction.Probe.TailOwnPlatform.inst j
        (fun e => (Tile.Construction.Probe.TailRouteReset.firstTile q .tail e).map
          Tile.Construction.Prefix.ProbeResetLN.spell)
      rw [ht]
  · exact ((by decide : (ym : Direction 3) ≠ zp) hd).elim

theorem star_continue_output (j : Fin 4) (a : PhysicalTile 3 Label)
    (ha : a ∈ Tile.Construction.Probe.StationFaces.TS) (q : Bool)
    (hae : a yp = some (.resetStart q .continueKey))
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (stile j a) x (turn j yp)) :
    x = Tile.Construction.Probe.Receivers.rtile j
      (.serial q .tail ⟨0, Tile.Construction.Probe.TailRouteReset.phase_length_pos .tail⟩) := by
  obtain ⟨g, hag, hxg⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have ht := Tile.Construction.Probe.Receivers.stile_face j a yp
    (.resetStart q .continueKey) hae (by intro p he; cases he)
  have hgl : g = Tile.Construction.Frames.Frozen.label j
      (labelSpell (.resetStart q .continueKey)) :=
    Option.some.inj (hag.symm.trans ht)
  subst g
  apply star_continue_receiver j q (stile j a)
    (Tile.Construction.Probe.Receivers.stile_mem_U5 j ha) (turn j yp) ht x hx
  simpa only [← Tile.Construction.FrameZero.ProbeTailOwnFibre.turn_opp, show yp.opposite =
      ym by rfl] using hxg

theorem star_terminal_output (j : Fin 4) (a : PhysicalTile 3 Label)
    (ha : a ∈ Tile.Construction.Probe.StationFaces.TS) (q : Bool)
    (hae : a yp = some (.resetStart q .terminalKey))
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (stile j a) x (turn j yp)) :
    x = Tile.Construction.FrameZero.ApexSeamRepair.apexHead (j + 2) q := by
  obtain ⟨g, hag, hxg⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hout : stile j a (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j) =
      some (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel (j + 2) q) := by
    rw [Tile.Construction.Probe.Terminal.terminal_stile j ha hae]
    exact Tile.Construction.Probe.Terminal.seamFork_output j q
  have hgl : g = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel (j + 2) q :=
    Option.some.inj (hag.symm.trans hout)
  subst g
  exact Tile.Construction.Probe.Terminal.star_seam_receiver j ha hae hx hxg

theorem terminal_apex_tile (c : ReceiverContext code) (q : Bool) :
    Tile.Construction.FrameZero.ApexSeamRepair.apexHead (c.turn + 2) q =
      Tile.Construction.Intake.TailConcrete.apexTile c.side q 0 := by
  change Tile.Construction.FrameZero.ApexSeamRepair.apexHead (c.side + 2 + 2) q = _
  rw [Tile.Construction.Probe.Terminal.side_add]
  rfl

theorem continue_tile_actual (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Probe.Receivers.rtile (side + 2)
      (.serial (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) .tail
        ⟨0, Tile.Construction.Probe.TailRouteReset.phase_length_pos .tail⟩) =
      Tile.Construction.Prefix.ProbeTailDrivers.renderS side
          (Tile.Construction.Reset.TailHead.tailSourceMove p 0).2 := by
  cases p <;> rfl

theorem localAt_nbr (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) (d : Direction 3) :
    nbr ((c.probeMoves hcode hseed row).get i).1 (turn c.turn d) =
      c.place (nbr (localAt c row i).1 d) := by
  rw [get_localAt]
  exact Tile.Construction.Chain.Registration.place_nbr c _ d

theorem probe_nonterminal_contact (c : ReceiverContext code)
    (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (hi : i.val + 1 < (c.probeMoves hcode hseed row).length) :
    ReceiverContact c (.probe row i) := by
  intro E x hx hpos
  obtain ⟨d, rfl⟩ : ∃ d : Direction 3, E = turn c.turn d :=
    ⟨(turn c.turn).symm E, by simp⟩
  by_cases hblocked : nbr ((c.probeMoves hcode hseed row).get i).1 (turn c.turn d) ∈
      (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).Blk
  · exact Or.inl hblocked
  right
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    ((c.probeMoves hcode hseed row).get i).2 x (turn c.turn d) at hpos
  rw [get_localAt] at hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    (stile c.turn (localAt c row i).2) x (turn c.turn d) at hpos
  have hn : (localAt c row i).2 d ≠ none := by
    intro blank
    obtain ⟨g, hg, _⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
    rw [Tile.Construction.Probe.Receivers.stile_none c.turn _ d blank] at hg
    cases hg
  have hdi : d ≠ inF (localAt c row i).2 := by
    intro he
    apply hblocked
    rw [he]
    exact probe_input_mem_Blk c row i
  let j : Fin (c.probeMoves hcode hseed row).length := ⟨i.val + 1, hi⟩
  obtain ⟨o, l, hgeo, hface, hdec, hoi⟩ := probe_forward c row i j rfl
  have hon : (localAt c row i).2 o ≠ none := by simp [hface]
  obtain ⟨t, ht, m, hm, hrep⟩ := localAt_station c row i
  have htile : (localAt c row i).2 = m.2 := by
      simpa only [translateMove] using congrArg (fun x : TMove => x.2) hrep
  have here (q : Position 3)
      (hq : q ∈ ({Tile.Construction.Passes.Lift.TypedDriver.readGuard t.2.1,
        Tile.Construction.Passes.Lift.TypedDriver.exitGuard t.2.2.isEmpty} : Finset (Position 3))) :
      nbr m.1 d ≠ q := by
    intro hq'
    apply hblocked
    rw [localAt_nbr, hrep]
    change c.place (nbr (Position.translate _ (Position.translate _ m.1)) d) ∈ _
    rw [Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate,
        Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate, hq']
    exact probe_cut_mem_Blk c row i _ (row_guard_mem c row t ht q hq)
  have there (q : Position 3)
      (hq : q ∈ ({Tile.Construction.Passes.Lift.TypedDriver.readGuard t.2.1,
        Tile.Construction.Passes.Lift.TypedDriver.exitGuard t.2.2.isEmpty} : Finset (Position 3))) :
      nbr m.1 o ≠ q := by
    intro hq'
    apply probe_row_cut_disjoint c row j _ (row_guard_mem c row t ht q hq)
    rw [get_localAt]
    change c.place (localAt c row j).1 = _
    rw [← hgeo, hrep]
    change c.place (nbr (Position.translate _ (Position.translate _ m.1)) o) = _
    rw [Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate,
        Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate, hq']
  have hd : d = o := station_outputs_unique
    (Tile.Construction.Prefix.ProbeTailDrivers.bitOf (Tile.Construction.Probe.RowFrame.rowParity
        row.val)) t.1 t.2.1
    m hm t.2.2.isEmpty d o
    (by simpa only [htile] using hn) (by simpa only [htile] using hon)
    (by simpa only [htile] using hdi) (by simpa only [htile] using hoi)
    (here _ (by simp)) (there _ (by simp))
    (here _ (by simp)) (there _ (by simp))
  subst d
  have hxt := star_decoded_output c.turn (localAt c row i).2
    (localAt_mem_TS c row i) o l hface (localAt c row j).2 hdec x hx hpos
  refine ⟨.probe row j, ReceiverEdge.probe row i j rfl, ?_⟩
  change (c.probeMoves hcode hseed row).get j =
    (nbr ((c.probeMoves hcode hseed row).get i).1 (turn c.turn o), x)
  rw [get_localAt c row j, localAt_nbr]
  exact Prod.ext (congrArg c.place hgeo.symm) hxt.symm

theorem get_zero_of_head {α : Type*} (l : List α) (a : α) (h : l.head? = some a) :
    ∃ hp : 0 < l.length, l.get ⟨0,hp⟩ = a := by
  cases l with
  | nil => cases h
  | cons x xs => exact ⟨Nat.succ_pos _, Option.some.inj h⟩

theorem probe_get_last (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (hi : i.val + 1 = (c.probeMoves hcode hseed row).length) :
    (ReceiverRole.probe row i : ReceiverRole hcode hseed c).move =
      probeLast c row.val := by
  have h := context_probe_last (hcode := hcode) (hseed := hseed) c row
  rw [List.getLast?_eq_getElem?,
    show (c.probeMoves hcode hseed row).length - 1 = i.val by omega,
    List.getElem?_eq_getElem i.isLt] at h
  change (c.probeMoves hcode hseed row).get i = _
  rw [List.get_eq_getElem]
  exact Option.some.inj h

theorem probeLast_neighbor (c : ReceiverContext code) (k : Nat) (d : Direction 3) :
    nbr (probeLast c k).1 (turn c.turn d) =
      c.place (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
        (nbr (pos 31 1 0) d)) := by
  change nbr (c.place (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M
      c.fields.ds k)
    (pos 31 1 0))) (Tile.Construction.Family.OwnedFrame.turnJ c.turn d) = _
  rw [Tile.Construction.Chain.Registration.place_nbr]
  congr 1
  exact Tile.Construction.Passes.Driver.translate_comm d.step _ _

theorem placed_station_before_fork (c : ReceiverContext code) (v : Position 3)
    (p : Bool) (s : State) (b : Bool) :
    ∃ pre : List (PhysicalMove 3 String),
      (stationPiece p s b).map (Tile.Construction.Probe.ForwardChain.placedMove c v) =
        pre ++ [Tile.Construction.Probe.ForwardChain.placedMove c v
          (pos 31 1 0, forkTile p s b)] ∧
      c.place (Position.translate v (pos 30 1 0)) ∈ pre.map Prod.fst := by
  let pre := (Tile.Construction.Prefix.ProbeStation.nativePiece p s b ++
      guidePiece p (step s b).2).map
    (Tile.Construction.Probe.ForwardChain.placedMove c v)
  refine ⟨pre, ?_, ?_⟩
  · simp only [pre, stationPiece, List.map_append, List.map_cons, List.map_nil]
  · dsimp only [pre]
    rw [List.map_map]
    apply List.mem_map.mpr
    refine ⟨(pos 30 1 0, Tile.Construction.Prefix.ProbeGuide.guideTile p (step s b).2
        (62 : Fin 63)),
      ?_, rfl⟩
    apply List.mem_append_right
    unfold guidePiece
    apply List.mem_map.mpr
    refine ⟨(62 : Fin 63), by simp, ?_⟩
    rw [Tile.Construction.Prefix.ProbeTailRouteProbeGeom.guide_last]

theorem probe_pass_before_fork (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b : Bool) (w : List Bool) :
    ∃ pre : List (PhysicalMove 3 String),
      (((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
        (simulator code hcode hseed) s (b :: w)).map
          (Tile.Construction.Probe.ForwardChain.placedPlacement c v)) =
        pre ++ [Tile.Construction.Probe.ForwardChain.placedMove c v (pos 31 1 0,
          forkTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p)
            (Tile.Construction.Probe.ForwardChain.lastPair s b w).1
            (Tile.Construction.Probe.ForwardChain.lastPair s b w).2)] ∧
      c.place (Position.translate v (pos 30 1 0)) ∈ pre.map Prod.fst := by
  induction w generalizing s b with
  | nil =>
      rw [Tile.Construction.Probe.ForwardChain.probe_pass_cons, List.map_append,
        Tile.Construction.Probe.ForwardChain.probe_pass_nil, List.map_nil, List.append_nil,
        Tile.Construction.Probe.ForwardChain.probe_station_eq]
      simp only [List.length_nil, Tile.Construction.Passes.Driver.Driver.origin_zero]
      have hz : Position.translate v 0 = v := by
        funext k
        simp [Position.translate]
      rw [hz]
      exact placed_station_before_fork c v (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b
  | cons b' w ih =>
      rw [Tile.Construction.Probe.ForwardChain.probe_pass_cons, List.map_append]
      obtain ⟨pre, he, hmem⟩ := ih (step s b).2 b'
      refine ⟨(((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).stationSchedule
        (simulator code hcode hseed) s b (b' :: w).length).map
          (Tile.Construction.Probe.ForwardChain.placedPlacement c v)) ++ pre, ?_, ?_⟩
      · rw [he, List.append_assoc]
        rfl
      · rw [List.map_append]
        exact List.mem_append_right _ hmem

theorem probe_last_input_mem_Blk (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (hi : i.val + 1 = (c.probeMoves hcode hseed row).length) :
    c.place (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds
        row.val)
      (pos 30 1 0)) ∈
      (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).Blk := by
  obtain ⟨pre, he, hmem⟩ := probe_pass_before_fork c
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
    (Tile.Construction.Probe.RowFrame.rowParity row.val) .head true (c.probeWord row.val).tail
  have hword : c.probeWord row.val = true :: (c.probeWord row.val).tail := rfl
  have hL : c.probeMoves hcode hseed row = pre ++ [probeLast c row.val] := by
    rw [context_probe_eq, hword]
    exact he
  have hlen : pre.length = i.val := by
    have hh := congrArg List.length hL
    simp only [List.length_append, List.length_singleton] at hh
    omega
  have htake : (c.probeMoves hcode hseed row).take i.val = pre := by
    calc
      _ = (pre ++ [probeLast c row.val]).take i.val := congrArg (fun l => l.take i.val) hL
      _ = pre := by rw [←hlen, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  change _ ∈ cellsBefore (c.probeMoves hcode hseed row) i.val
  unfold cellsBefore
  rw [htake]
  exact hmem

theorem probe_last_cap_mem_Blk (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    c.place (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds
        row.val)
      (pos 31 1 1)) ∈
      (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).Blk := by
  let D := Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS c.side c.C c.M c.fields.ds row.val
  let w := Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val
  let v := Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val
  let z := D.lastStation State.head true w
  have hm : (z.1, z.2, ([] : List Bool)) ∈ D.stations .head (true :: w) :=
    D.lastStation_mem_stations _ true w
  have hcar : Position.translate v (pos 31 1 1) ∈ D.carried z.1 z.2 true := by
    change Position.translate v (pos 31 1 1) ∈
      ({Tile.Construction.Passes.Lift.TypedDriver.readGuard z.2,
          Tile.Construction.Passes.Lift.TypedDriver.exitGuard true} : Finset (Position 3)).image
        (Position.translate v)
    apply Finset.mem_image.mpr
    refine ⟨pos 31 1 1, ?_, rfl⟩
    simp [Tile.Construction.Passes.Lift.TypedDriver.exitGuard]
  apply probe_cut_mem_Blk c row i
  change Position.translate v (pos 31 1 1) ∈ D.cutOccupied .head true w
  unfold Tile.Construction.Passes.Driver.Driver.cutOccupied
  apply Finset.mem_union_left
  apply Tile.Construction.Passes.Declared.mem_listUnion.mpr
  refine ⟨(z.1, z.2, ([] : List Bool)), hm, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨Position.translate v (pos 31 1 1), hcar, ?_⟩
  simp only [List.length_nil, Tile.Construction.Passes.Driver.Driver.origin_zero,
      Tile.Construction.Passes.Driver.translate_zero]

theorem probe_last_contact (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (hi : i.val + 1 = (c.probeMoves hcode hseed row).length) :
    ReceiverContact c (.probe row i) := by
  intro e x hx hpos
  let p := Tile.Construction.Probe.RowFrame.rowParity row.val
  let sb := Tile.Construction.Probe.ForwardChain.lastPair State.head true (c.probeWord row.val).tail
  let a := forkTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) sb.1 sb.2
  have ha : a ∈ Tile.Construction.Probe.StationFaces.TS := by
    apply (Tile.Construction.Prefix.ProbeFamily.mem_stationFamily_stock_iff a).mpr
    refine ⟨Tile.Construction.Prefix.ProbeTailDrivers.bitOf p, sb.1, sb.2, pos 31 1 0, ?_⟩
    change (pos 31 1 0, a) ∈ (_ ++ _) ++ [(pos 31 1 0, a)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hm := probe_get_last c row i hi
  obtain ⟨d, rfl⟩ : ∃ d : Direction 3, e = turn c.turn d :=
    ⟨(turn c.turn).symm e, by simp⟩
  rw [hm] at hpos ⊢
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    (stile c.turn a) x (turn c.turn d) at hpos
  have hn : a d ≠ none := by
    intro hd
    obtain ⟨g, hg, _⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
    rw [Tile.Construction.Probe.Receivers.stile_none c.turn a d hd] at hg
    cases hg
  have hd : d = xm ∨ d = zp ∨ d = yp := by
    by_cases hx' : d = xm
    · exact Or.inl hx'
    by_cases hz' : d = zp
    · exact Or.inr (Or.inl hz')
    by_cases hy' : d = yp
    · exact Or.inr (Or.inr hy')
    exact (hn (by simp [a, forkTile, hx', hz', hy'])).elim
  rcases hd with rfl | rfl | rfl
  · left
    rw [probeLast_neighbor]
    exact probe_last_input_mem_Blk c row i hi
  · left
    rw [probeLast_neighbor]
    exact probe_last_cap_mem_Blk c row i
  · right
    have hdone := context_row_done c row.val (by have := row.isLt; omega)
    change (step sb.1 sb.2).2 =
      if row.val < c.height then .done false else .done true at hdone
    by_cases hr : row.val < c.height
    · rw [if_pos hr] at hdone
      have hae : a yp = some (.resetStart (Tile.Construction.Prefix.ProbeTailDrivers.bitOf
          p) .continueKey) := by
        simp [a, forkTile, hdone, Tile.Construction.Prefix.ProbeStation.resetKey, xm, zp, yp]
      have hxt : x = (resetFirst c row.val).2 :=
        (star_continue_output c.turn a ha (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) hae x
            hx hpos).trans
          (continue_tile_actual c.side p)
      let row' : Fin c.height := ⟨row.val, hr⟩
      obtain ⟨hj, hget⟩ := get_zero_of_head (c.resetMoves hcode hseed row')
        (resetFirst c row.val) (context_reset_head c row')
      let j : Fin (c.resetMoves hcode hseed row').length := ⟨0, hj⟩
      refine ⟨.reset row' j, ReceiverEdge.probeReset row row' i j rfl hi rfl, ?_⟩
      change (c.resetMoves hcode hseed row').get j = _
      rw [show (c.resetMoves hcode hseed row').get j = resetFirst c row.val from hget,
        probeLast_neighbor]
      exact Prod.ext rfl hxt.symm
    · rw [if_neg hr] at hdone
      have hrow : row.val = c.height := by have := row.isLt; omega
      have hae : a yp = some (.resetStart (Tile.Construction.Prefix.ProbeTailDrivers.bitOf
          p) .terminalKey) := by
        simp [a, forkTile, hdone, Tile.Construction.Prefix.ProbeStation.resetKey, xm, zp, yp]
      have hxt : x = Tile.Construction.Intake.TailConcrete.apexTile c.side
          (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) 0 :=
        (star_terminal_output c.turn a ha (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) hae x
            hx hpos).trans
          (terminal_apex_tile c (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p))
      refine ⟨.apex 0, ReceiverEdge.probeApex row i 0 hrow hi rfl, ?_⟩
      rw [apex_zero_eq, probeLast_neighbor]
      dsimp only [p] at hxt
      rw [hrow] at hxt ⊢
      exact Prod.ext rfl hxt.symm

theorem probe_contact (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    ReceiverContact c (.probe row i) := by
  by_cases hn : i.val + 1 < (c.probeMoves hcode hseed row).length
  · exact probe_nonterminal_contact c row i hn
  · exact probe_last_contact c row i (by have := i.isLt; omega)

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Exactly the original current-occurrence SourceRegistration conclusion. -/
theorem raw_probe_admitted_proof (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (row : Fin (context.height + 1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (source : (prevOf T child atRank parent earlier).source =
      .receiver context (.probe row index)) :
    ∃ reg : AuthRegistration history child,
      EdgeData (raw := raw) (prevOf T child atRank) reg ∧
      ∀ d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
          reg.source = .dispatch d →
        SelectedRootBindingPrior (prevOf T child atRank) d.source.root := by
  exact Tile.Construction.Select.InteriorLift.receiver_interior T child atRank parent earlier
      parentRef
    context (.probe row index) source (probe_contact context row index)

end

end Tile.Construction.Probe.Registration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Probe in
open Tile.Construction.Probe.Registration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Prefix.ProbeState (State step) in
open Tile.Construction.Prefix.ProbeReader (Label Parity rawTile readerPos readerPiece labelSpell) in
open Tile.Construction.Prefix.ProbeStation (stationPiece forkTile) in
open Tile.Construction.Probe.StationChain (TMove FLink) in
open Tile.Construction.Probe.StationFaces (inF) in
open Tile.Construction.Probe.Receivers (stile) in
open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn) in
open Tile.Construction.Probe.TailRouteProbeDecoder (D) in
open Tile.Construction.Intake.Parents (probeLast resetFirst context_probe_eq context_probe_head) in
open Tile.Construction.Prefix.ProbeStore (tile2) in
open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (startL runL termL retA retB loL) in
open Tile.Construction.Prefix.ProbeGuide (guidePiece) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (row : Fin (context.height + 1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (source : (prevOf T child atRank parent earlier).source =
      .receiver context (.probe row index)),
    ∃ reg : AuthRegistration history child,
      EdgeData (raw := raw) (prevOf T child atRank) reg ∧
      ∀ d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
          reg.source = .dispatch d →
        SelectedRootBindingPrior (prevOf T child atRank) d.source.root :=
  @Tile.Construction.Probe.Registration.raw_probe_admitted_proof
end
