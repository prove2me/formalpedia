-- Prove2me | solution 1 for Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6e_base_noV
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:17:15.237346+00:00
-- url     : https://prove2.me/submissions/4656b4bd-c088-4b70-bed2-ae7ed37bb444

import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp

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

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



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

-- source: Tile.Construction.Travel.TrvStationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationRegistration

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace SourceGrammar

theorem append {a b : String} (ha : NoV a) (hb : NoV b) : NoV (a ++ b) := by
  simpa only [NoV, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem nat (n : Nat) : NoV (toString n) := by
  intro h
  exact (by decide : ('V').isDigit ≠ true)
    (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'V' (by simpa using h))

theorem conditional (P : Prop) [Decidable P] {a b : String}
    (ha : NoV a) (hb : NoV b) : NoV (if P then a else b) := by
  split <;> assumption

theorem bits_noV (w : List Bool) : NoV (Tile.Construction.Prefix.State.bitsCode w) := by
  induction w with
  | nil => change NoV ""; unfold NoV; decide
  | cons b w ih =>
    cases b <;> dsimp only [Tile.Construction.Prefix.State.bitsCode] <;>
      apply append <;> first | exact ih | (unfold NoV; decide)

theorem q6_name_noV (s : Tile.Construction.Prefix.State.State) :
    NoV (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.State.sourceName]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_bool_noV (b : Bool) : NoV (Tile.Construction.Prefix.ProbeState.boolCode
    b) := by
  cases b <;> unfold NoV Tile.Construction.Prefix.ProbeState.boolCode <;> decide

theorem probe_name_noV (s : Tile.Construction.Prefix.ProbeState.State) :
    NoV (Tile.Construction.Prefix.ProbeState.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.ProbeState.sourceName]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_state_noV (p : Bool) (s : Tile.Construction.Prefix.State.State) :
    NoV (Tile.Construction.Prefix.Spelling.stateSpell p s) := by
  dsimp only [Tile.Construction.Prefix.Spelling.stateSpell,
      Tile.Construction.Prefix.Spelling.paritySpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_transition_noV (t : Tile.Construction.Prefix.PrefixStructuralReader.Transition) :
    NoV (Tile.Construction.Prefix.Spelling.transitionSpell t) := by
  dsimp only [Tile.Construction.Prefix.Spelling.transitionSpell,
      Tile.Construction.Prefix.Spelling.paritySpell,
    Tile.Construction.Prefix.Spelling.bitSpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_store_noV (e : Tile.Construction.Prefix.PrefixStructuralReader.StoreEdge) :
    NoV (Tile.Construction.Prefix.Spelling.storeEdgeSpell e) := by
  cases e <;> unfold NoV Tile.Construction.Prefix.Spelling.storeEdgeSpell <;> decide

theorem q6_north_noV (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    NoV (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
    Tile.Construction.Prefix.Spelling.northBase, Tile.Construction.Prefix.Spelling.paritySpell,
    Tile.Construction.Prefix.Spelling.bitSpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_guide_noV (p : Bool) (s : Tile.Construction.Prefix.State.State)
    (g : Tile.Construction.Prefix.PrefixStructuralReader.GuidePort) :
    NoV (Tile.Construction.Prefix.Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.guidePortSpell,
    Tile.Construction.Prefix.Spelling.paritySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_reset_noV (k : Tile.Construction.Prefix.PrefixStructuralReader.ResetKey) :
    NoV (Tile.Construction.Prefix.Spelling.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.Spelling.resetKeySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- Structural induction retains the original recursive downDown labels;
there is no bound or enumeration of Q6 states or words. -/
theorem q6_label_noV (g : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    'V' ∉ (Tile.Construction.Prefix.Spelling.labelSpell g).toList := by
  change NoV _
  induction g <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
    Tile.Construction.Prefix.Spelling.paritySpell, Tile.Construction.Prefix.Spelling.bitSpell]
  all_goals repeat first | assumption | ((
                                            first
                                                | with_reducible_and_instances
                                                    apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                                                | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                                                | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                                                | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                                                | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                                                | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_state_noV (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State) :
    NoV (Tile.Construction.Prefix.ProbeReader.stateSpell p s) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.stateSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_transition_noV (t : Tile.Construction.Prefix.ProbeReader.Transition) :
    NoV (Tile.Construction.Prefix.ProbeReader.transitionSpell t) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.transitionSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell,
    Tile.Construction.Prefix.ProbeReader.bitSpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_north_noV (g : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    NoV (Tile.Construction.Prefix.ProbeReader.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
    Tile.Construction.Prefix.ProbeReader.northBase,
        Tile.Construction.Prefix.ProbeReader.paritySpell,
    Tile.Construction.Prefix.ProbeReader.bitSpell]
  all_goals repeat first | ((
                               first
                                   | with_reducible_and_instances
                                       apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                                   | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                                   | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide))) | split

theorem probe_guide_noV (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (g : Tile.Construction.Prefix.ProbeReader.GuidePort) :
    NoV (Tile.Construction.Prefix.ProbeReader.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.guidePortSpell,
    Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_reset_noV (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    NoV (Tile.Construction.Prefix.ProbeReader.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.ProbeReader.resetKeySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- The PROBE source constructor grammar shares the same invariant, with
arbitrary original state prefixes and countdown values. -/
theorem probe_label_noV (g : Tile.Construction.Prefix.ProbeReader.Label) :
    'V' ∉ (Tile.Construction.Prefix.ProbeReader.labelSpell g).toList := by
  change NoV _
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
    Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_namespace_noV (l : String) (h : NoV l) :
    NoV (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  repeat first | assumption | ((
                                  first
                                      | with_reducible_and_instances
                                          apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                                      | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                                      | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                                      | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                                      | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                                      | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_first_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    NoV (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_final_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    NoV (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_edge_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    NoV (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.edgeStem,
    Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- Working-reset namespace wrapping is used only on its actual source
arguments; an unrestricted arbitrary String would not imply this invariant. -/
theorem reset_role_noV (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : NoV l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_noV _
      | with_reducible exact reset_final_noV _
      | with_reducible exact reset_edge_noV _ _
  | inr b =>
    cases b <;> simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetFork,
      Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_noV _
      | with_reducible exact reset_namespace_noV _ (by unfold NoV; decide)

theorem return_port_noV (a : Tile.Construction.Prefix.Return.Port) :
    NoV (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
      Tile.Construction.Prefix.Return.lab]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_reset_port_noV (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    NoV (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_noV (.north (.lo (!b) .head 3))
  | edge p ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
          Tile.Construction.Prefix.ProbeReader.paritySpell]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
        Tile.Construction.Prefix.ProbeReader.paritySpell]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem seal_port_noV (a : Tile.Construction.Prefix.SealLN.Port) :
    NoV (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_noV (.north (.lo false .head 3))
  | edge ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.SealLN.spell,
        Tile.Construction.Prefix.SealLN.phaseName,
      Tile.Construction.Prefix.SealLN.oddNamespace]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell, Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- Complete original Z10B core source walk. The source seed and DROP
branches remain separate because their PRIVATE strings can contain V. -/
theorem q6_core_noV : Tile.Construction.FrameZero.Core.coreFamily.FaceLabelsIn
    (fun _ l => 'V' ∉ l.toList) := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_noV m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_noV r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_noV m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_noV m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        NoV m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_noV a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact append (hbase _ m hm) (by unfold NoV; decide)
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_noV m

theorem even_label_noV (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    NoV (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
        Tile.Construction.Prefix.EvenStation.backwriteIn]
    repeat ((
               first
                   | with_reducible_and_instances
                       apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                   | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                   | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))
  case backwriteResume =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
        Tile.Construction.Prefix.EvenStation.backwriteResume]
    repeat ((
               first
                   | with_reducible_and_instances
                       apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                   | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                   | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))
  all_goals exact q6_label_noV _

theorem even_tile_noV
    (t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.EvenStation.spellTile t e = some l) : NoV l := by
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact even_label_noV a

theorem detour_noV (i : Fin Tile.Construction.Prefix.EvenStation.detour.length)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some l) : NoV l := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  beta_reduce at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals dsimp only [Tile.Construction.Prefix.EvenStation.backwriteIn,
    Tile.Construction.Prefix.EvenStation.backwriteEdge,
        Tile.Construction.Prefix.EvenStation.backwriteResume]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem even_station_piece_noV (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (l : String) (h : t e = some l) : NoV l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩, _, he⟩ := List.mem_map.mp hm
    cases he
    exact even_tile_noV t0 e l h
  · split_ifs at hm
    · obtain ⟨i, _, he⟩ := List.mem_map.mp hm
      cases he
      exact detour_noV i e l h
    · simp at hm
  · obtain ⟨⟨q0,t0⟩, _, he⟩ := List.mem_map.mp hm
    cases he
    exact even_tile_noV t0 e l h

theorem even_station_noV :
    Tile.Construction.Prefix.EvenStation.family.FaceLabelsIn (fun _ l => NoV l) := by
  intro index e l h
  let t := Tile.Construction.Prefix.EvenStation.family.gen index
  have ht : t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock :=
    Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.Prefix.EvenStation.family index
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, eq⟩ := ht
  have face := h
  change t e = some l at face
  rw [← eq] at face
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
      List.getElem_mem i.2.isLt
  exact even_station_piece_noV i.1.1 i.1.2 cell.1 cell.2 hm e l face

theorem even_seal_port_noV (a : Tile.Construction.Prefix.SealLN.Port) :
    NoV (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell a) := by
  cases a with
  | launch => exact probe_label_noV (.north (.lo true .head 3))
  | edge ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
        Tile.Construction.Prefix.SealLN.phaseName]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
      Tile.Construction.Prefix.Stitch.resetEntry, Tile.Construction.Prefix.Stitch.returnExit]
    repeat ((
               first
                   | with_reducible_and_instances
                       apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                   | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                   | with_reducible
                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                   | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem faceNoV_union {F G : Tile.Construction.Family.Family String}
    (hF : F.FaceLabelsIn (fun _ l => NoV l)) (hG : G.FaceLabelsIn (fun _ l => NoV l)) :
    (F.union G).FaceLabelsIn (fun _ l => NoV l) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

/-- The complete original Q6E source, including the actual side-zero
PROBE fork replacement and retained seal, has the semantic discriminator. -/
theorem q6e_base_noV_proof :
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.FaceLabelsIn (fun _ l => 'V' ∉ l.toList) := by
  apply faceNoV_union even_station_noV
  apply faceNoV_union
  · intro i e l h
    change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces i e).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some l at h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact even_seal_port_noV a
  · apply faceNoV_union
    · intro i e l h
      exact q6_core_noV (.inr (.inr (.inr (.inr (.inl i))))) e l h
    · intro i e l h
      exact q6_core_noV (.inr (.inr (.inr (.inr (.inr i))))) e l h

end SourceGrammar

namespace QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

namespace ResetReceiver

open Tile.Construction.Travel.TrvComponentOrient

open Tile.Construction.Family.FOrientCore

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end ResetReceiver

namespace SourceRoute

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.Lift1J (LL stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Travel.TrvStationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Travel in
open Tile.Construction.Travel.TrvStationRegistration in
open Tile.Construction.Travel.TrvStationRegistration.SourceGrammar in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (ym yp xm xp zm zp) in
open Tile.Construction.Travel.TrvControl (State written) in
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG) in
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK) in
open Tile.Construction.Travel.TrvStationOrient (strTile rot) in
open Tile.Construction.Travel.TrvLabelDir (RecvDir) in
theorem solution :
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.FaceLabelsIn (fun _ l => 'V' ∉ l.toList) :=
  @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6e_base_noV_proof
end
