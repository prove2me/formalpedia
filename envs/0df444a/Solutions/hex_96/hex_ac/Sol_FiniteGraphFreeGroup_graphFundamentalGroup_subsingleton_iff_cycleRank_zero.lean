-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphFundamentalGroup_subsingleton_iff_cycleRank_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:02:47.021651+00:00
-- url     : https://prove2.me/submissions/26b20445-05c5-4db8-be0d-6ba9d2f82883

import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] [Fintype V] [FiniteQuiver V]
    [WeaklyConnected V] (root : V) :
    Subsingleton (graphFundamentalGroup root) ↔ cycleRank (V := V) = 0 := by
  constructor
  · intro h
    by_contra hzero
    have hpos : 0 < cycleRank (V := V) := Nat.pos_of_ne_zero hzero
    let e := graphFundamentalGroupEquiv root
    let i : Fin (cycleRank (V := V)) := ⟨0, hpos⟩
    have hne : FreeGroup.of i ≠ (1 : FreeGroup (Fin (cycleRank (V := V)))) :=
      of_ne_one i
    apply hne
    have heq := h.elim (e.symm (FreeGroup.of i)) (e.symm 1)
    calc
      FreeGroup.of i = e (e.symm (FreeGroup.of i)) := (e.apply_symm_apply _).symm
      _ = e (e.symm 1) := congrArg e heq
      _ = 1 := e.apply_symm_apply _
  · intro hzero
    constructor
    intro x y
    have hfree : Subsingleton (FreeGroup (Fin (cycleRank (V := V)))) := by
      rw [hzero]
      infer_instance
    let e := graphFundamentalGroupEquiv root
    apply e.injective
    exact hfree.elim _ _
end FiniteGraphFreeGroup
