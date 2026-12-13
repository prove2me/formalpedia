-- Prove2me | solution 1 for Hatcher.whitehead
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T14:42:05.140508+00:00
-- url     : https://prove2.me/submissions/31c0b38a-fe67-4364-9609-45d0bd35cf50
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.CWComplex.Classical.Basic
import Definitions.hex_a0.hex_0b.Def_Hatcher_HomotopyGroupMap
import Definitions.hex_b5.hex_50.Def_HatcherCofiber
import Definitions.hex_67.hex_1d.Def_SP4WeakHomotopy
import Theorems.hex_81.hex_4c.Thm_SP4Mission_whitehead_contractible
import Theorems.hex_82.hex_87.Thm_Hatcher_cofiber_of_bijective
import Theorems.hex_f9.hex_16.Thm_Hatcher_cofiber_contractible_equiv

set_option autoImplicit false

open scoped ContinuousMap
open Hatcher

universe u v

/-- The general Whitehead theorem: a CW map inducing bijections on all homotopy
groups is a homotopy equivalence, reduced to the already-proved contractible case.

  * `cofiber_of_bijective` produces a weakly contractible CW model `c` of the
    homotopy cofiber of `f` (the relative π-vanishing input);
  * `SP4Mission.whitehead_contractible` upgrades `WeaklyContractible c.space` to
    `ContractibleSpace c.space`;
  * `cofiber_contractible_equiv` turns the contractible cofiber into the required
    homotopy equivalence `e` with `e.toFun = f`. -/
theorem solution
    (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)]
    [ConnectedSpace X] [ConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X)
    (hf : ∀ n : ℕ, Function.Bijective
      (homotopyGroupMap f x₀ : HomotopyGroup.Pi n X x₀ → HomotopyGroup.Pi n Y (f x₀))) :
    ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f := by
  obtain ⟨c, hcweak⟩ := cofiber_of_bijective X Y f x₀ hf
  letI : TopologicalSpace c.space := c.instTop
  letI : T2Space c.space := c.instT2
  letI : Topology.CWComplex (Set.univ : Set c.space) := c.instCW
  have hccontr : @ContractibleSpace c.space c.instTop :=
    SP4Mission.whitehead_contractible c.space hcweak
  exact cofiber_contractible_equiv X Y f c hccontr
