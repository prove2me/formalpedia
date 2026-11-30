-- Prove2me | solution 1 for PvsNP.exists_hitting_tuple_of_miss_sum_lt
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:37:19.320838+00:00
-- url     : https://prove2.me/submissions/f9382e2d-9153-4264-aab9-5f1e3e3ac1bc

import Mathlib

set_option autoImplicit false

theorem solution {Word Mask : Type*}
    [Fintype Word] [Fintype Mask] [DecidableEq Mask]
    (miss : Word → Finset Mask) (k : ℕ)
    (small : (∑ w : Word, (miss w).card ^ k) < Fintype.card Mask ^ k) :
    ∃ points : Fin k → Mask, ∀ w, ∃ i, points i ∉ miss w := by
  classical
  let bad (w : Word) := (Finset.univ : Finset (Fin k → Mask)).filter
    (fun points => ∀ i, points i ∈ miss w)
  have cardBad (w : Word) : (bad w).card = (miss w).card ^ k := by
    let e : {points // points ∈ bad w} ≃ (Fin k → {x // x ∈ miss w}) :=
      { toFun := fun points i => ⟨points.val i, (Finset.mem_filter.mp points.prop).2 i⟩
        invFun := fun points => ⟨fun i => (points i).val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (points i).prop⟩⟩
        left_inv := fun _ => rfl
        right_inv := by intro points; funext i; exact Subtype.ext rfl }
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr e
  have coverSmall : (Finset.univ.biUnion bad).card <
      (Finset.univ : Finset (Fin k → Mask)).card := by
    have bound := Finset.card_biUnion_le (s := (Finset.univ : Finset Word)) (t := bad)
    simp_rw [cardBad] at bound
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact bound.trans_lt small
  obtain ⟨points, _, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card coverSmall
  refine ⟨points, fun w => ?_⟩
  by_contra! unwitnessed
  apply outside
  exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, unwitnessed⟩⟩

#print axioms solution
