-- Prove2me | solution 1 for Darpa018.GroupExtension.liftingObstruction_zero_iff_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T19:34:03.70515+00:00
-- url     : https://prove2.me/submissions/e526b372-3248-4563-b66a-91e7fc5c75a4

module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Tactic.NoncommRing
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Tactic.Group
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Definitions.hex_49.hex_03.Def_DarpaH2Lifting_Solution
public import Theorems.hex_02.hex_2e.Thm_Darpa018_GroupExtension_obstruction_zero_iff_lift

set_option autoImplicit false
@[expose] public section
public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Darpa018 Darpa018.GroupExtension
open scoped IsMulCommutative
variable {G E Q : Type} [Group G] [Group E] [Group Q]
variable (q : E →* Q) [IsMulCommutative q.ker]
variable (ρ : G →* Q) (l : G → E) (hl : ∀ g, q (l g) = ρ g)
namespace Darpa018.GroupExtension
theorem _root_.solution (hq : Function.Surjective q) :
    liftingObstruction q ρ hq = 0 ↔ ∃ f : G →* E, q.comp f = ρ :=
  obstruction_zero_iff_lift q ρ (chosenLift q ρ hq) (chosenLift_spec q ρ hq)
end Darpa018.GroupExtension
