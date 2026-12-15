-- Prove2me | solution 1 for Erdos128.Slab.half_target
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:49:32.071076+00:00
-- url     : https://prove2.me/submissions/ca957d04-a599-4170-9879-e4e18155f25c

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab
import Theorems.hex_04.hex_15.Thm_Erdos128_Slab_pullback_gen

section
namespace Erdos128.Slab

open Finset

noncomputable section

theorem sum_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

end

end Erdos128.Slab
end

section
namespace Erdos128.Slab

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

omit [DecidableEq V] in
theorem mass_nonneg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (j : Fin 5) :
    0 ≤ mass f x j :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hx0 v]

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in
theorem solution {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (i : Fin 5) (b : Bool)
    (ht0 : 0 ≤ 1 / 2 - pairW f x i) (ht3 : 1 / 2 - pairW f x i ≤ mass f x (i + 3))
    (ht4 : 1 / 2 - pairW f x i ≤ mass f x (i + 4)) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ (1 / 2 - pairW f x i) * (if b then mass f x (i + 2) else mass f x i) +
        badIn G f (if b then {i, i + 2, i + 3} else {i, i + 2, i + 4}) x := by
  set m := mass f x with hm
  set t := 1 / 2 - pairW f x i with ht
  set w : Fin 5 → ℝ := ![m i, 0, m (i + 2), if b then t else 0, if b then 0 else t] with hw
  have hm0 : ∀ j, 0 ≤ m j := mass_nonneg hx0 f
  have hwm : ∀ k, 0 ≤ w k ∧ w k ≤ m (i + k) := by
    intro k
    fin_cases k <;> cases b <;>
      simp [hw, hm0, ht0, ht3, ht4]
  have hsupp : ∀ k, w k ≠ 0 →
      i + k ∈ (if b then ({i, i + 2, i + 3} : Finset (Fin 5)) else {i, i + 2, i + 4}) := by
    intro k hk
    fin_cases k <;> cases b <;> simp_all
  set z : Fin 5 → ℝ := fun j => w (j - i) with hz
  have hzm : ∀ j, 0 ≤ z j ∧ z j ≤ m j := by
    intro j
    have := hwm (j - i)
    simpa [hz, add_sub_cancel] using this
  have hzs : ∑ j, z j = 1 / 2 := by
    rw [show ∑ j, z j = ∑ k, w k from Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl),
      sum_five]
    cases b <;> simp [hw, ht, pairW, hm]
  have hused : ∀ j, z j ≠ 0 →
      j ∈ (if b then ({i, i + 2, i + 3} : Finset (Fin 5)) else {i, i + 2, i + 4}) := by
    intro j hj
    have := hsupp (j - i) hj
    simpa [add_sub_cancel] using this
  obtain ⟨y, hy, hys, hyw⟩ := pullback_gen (G := G) hx0 f z hzm hzs _ hused
  refine ⟨y, hy, hys, hyw.trans (le_of_eq ?_)⟩
  congr 1
  have hrot : e5 z = e5 w := by
    unfold e5
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ (fun j => ?_)
    simp only [hz, Equiv.subRight_apply]
    rw [show j + 1 - i = j - i + 1 by abel]
  rw [hrot]
  cases b
  · simp [e5, sum_five, hw]
  · simp [e5, sum_five, hw]; ring
