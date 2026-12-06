-- Prove2me | solution 1 for Tile.Construction.Prefix.PrefixeTypedProbe.reset_off
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:19:30.734563+00:00
-- url     : https://prove2.me/submissions/58f72f04-79c2-45a9-8e7f-08e6c5dc969e

import Definitions.hex_a5.hex_28.Def_Tile_Construction_FrameZero_Base_grp
import Theorems.hex_3c.hex_6e.Thm_Tile_Construction_Prefix_PrefixeTypedProbe_probe_label_off
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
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
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.Char.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Mathlib.Computability.Primrec.List

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.PrefixeTypedOff
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOff

/-- A string that is `String.ofList` of a separating stem is `Off`. -/
theorem off_of_sep (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : SepC pc) :
    Off p := by
  intro rest c hc hpre
  subst hp
  rw [String.toList_ofList] at hpre
  obtain ⟨h1, h2⟩ := h c hc
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append pc rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

/-- `Off` is stable under appending. -/
theorem Off.append {ℓ : String} (h : Off ℓ) (x : String) : Off (ℓ ++ x) := by
  intro rest c hc hpre
  rw [String.toList_append, List.append_assoc] at hpre
  exact h _ c hc hpre

end Tile.Construction.Prefix.PrefixeTypedOff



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

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem reset_port_off_edge : ∀ p ph i, Off (Tile.Construction.Prefix.ProbeResetLN.spell (.edge p ph i)) := by
  intro p ph i
  cases p <;> cases ph <;> ((
                               (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                                   Tile.Construction.Prefix.ProbeResetLN.phaseStem,
                                   paritySpell]
                                try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                                  String.reduceAppend]
                                (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                    repeat (first
                                        | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                    exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                                        (by decide +kernel)))
                                        | apply Off.append))))))

theorem reset_port_off_continueIn : ∀ p, Off (Tile.Construction.Prefix.ProbeResetLN.spell (.continueIn p)) := by
  intro p
  cases p <;> ((
                  (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
                      paritySpell]
                   try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem reset_port_off_terminalIn : ∀ p, Off (Tile.Construction.Prefix.ProbeResetLN.spell (.terminalIn p)) := by
  intro p
  cases p <;> ((
                  (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
                      paritySpell]
                   try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem reset_port_off_tailFork : ∀ p, Off (Tile.Construction.Prefix.ProbeResetLN.spell (.tailFork p)) := by
  intro p
  cases p <;> ((
                  (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
                      paritySpell]
                   try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem reset_port_off_lower : ∀ p first, Off (Tile.Construction.Prefix.ProbeResetLN.spell (.lower p first)) := by
  intro p first
  cases p <;> cases first <;> ((
                                  (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                                      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
                                      paritySpell]
                                   try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                                     String.reduceAppend]
                                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                       repeat (first
                                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                                           (by decide +kernel)))
                                           | apply Off.append))))))

theorem reset_port_off_westIn : ∀ p, Off (Tile.Construction.Prefix.ProbeResetLN.spell (.westIn p)) := by
  intro p
  cases p <;> ((
                  (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
                      paritySpell]
                   try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem reset_port_off_arrive : ∀ p, Off (Tile.Construction.Prefix.ProbeResetLN.spell (.arrive p)) := by
  intro p
  cases p <;> ((
                  (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
                      paritySpell]
                   try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem reset_port_off_upper : ∀ p, Off (Tile.Construction.Prefix.ProbeResetLN.spell (.upper p)) := by
  intro p
  cases p <;> ((
                  (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
                      paritySpell]
                   try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem reset_port_off_launch : ∀ p, Off (Tile.Construction.Prefix.ProbeResetLN.spell (.launch p)) := by
  intro p
  exact probe_label_off (.north (.lo (!p) .head 3))

theorem reset_port_off_r2 : Off (Tile.Construction.Prefix.ProbeResetLN.spell (.r2)) := by
  show Off "c43-r1-r2-port[]"
  ((
      exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
          (by decide +kernel)))

/-- **Every PROBE reset port is spelled outside the fine odd namespace.** -/
theorem reset_port_off (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Off (Tile.Construction.Prefix.ProbeResetLN.spell p) := by
  cases p with
  | edge p ph i => exact reset_port_off_edge p ph i
  | continueIn p => exact reset_port_off_continueIn p
  | terminalIn p => exact reset_port_off_terminalIn p
  | tailFork p => exact reset_port_off_tailFork p
  | lower p first => exact reset_port_off_lower p first
  | westIn p => exact reset_port_off_westIn p
  | arrive p => exact reset_port_off_arrive p
  | upper p => exact reset_port_off_upper p
  | launch p => exact reset_port_off_launch p
  | r2 => exact reset_port_off_r2

/-- **The retained PROBE reset stock is outside the fine odd namespace.** -/
theorem reset_off_proof (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  obtain ⟨r, -, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact reset_port_off p

end Tile.Construction.Prefix.PrefixeTypedProbe



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.PrefixeTypedProbe in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Prefix.PrefixeTypedOff in
open Tile.Construction.Passes.Lift.SpellChars (nameChars) in
open Tile.Construction.Prefix.ProbeState in
open Tile.Construction.Prefix.ProbeReader in
theorem solution :
    ∀ (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ),
    Off ℓ :=
  @Tile.Construction.Prefix.PrefixeTypedProbe.reset_off_proof
end
