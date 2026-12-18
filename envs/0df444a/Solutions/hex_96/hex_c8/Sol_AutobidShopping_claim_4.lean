-- Prove2me | solution 1 for AutobidShopping.claim_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:34:36.988479+00:00
-- url     : https://prove2.me/submissions/f109efcf-e8d5-465e-88f8-ef287865b3ac

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets

open AutobidShopping Filter Topology
theorem solution {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) (k : ℕ) :
    ∀ x ∈ topSet a k \ topSet (optAlloc v a) k,
      ∀ y ∈ topSet (optAlloc v a) k \ topSet a k, x.1 ≠ y.1 := by
  classical
  intro x hx y hy howner
  let f := fun t => OrderDual.toDual (v (a t))
  let σ := Tuple.sort f
  have sx := Finset.mem_sdiff.mp hx
  have sy := Finset.mem_sdiff.mp hy
  simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at sx sy
  have hxy : a.symm x < a.symm y := Fin.mk_lt_mk.mpr (lt_of_lt_of_le sx.1 sy.2)
  have hyx : (optAlloc v a).symm y < (optAlloc v a).symm x := Fin.mk_lt_mk.mpr (lt_of_lt_of_le sy.1 sx.2)
  let u := (optAlloc v a).symm y
  let w := (optAlloc v a).symm x
  have hu : σ u = a.symm y := σ.apply_symm_apply _
  have hw : σ w = a.symm x := σ.apply_symm_apply _
  have hbid := ha _ _ hxy.le
  simp only [Equiv.apply_symm_apply, uniformBids, howner] at hbid
  have hval := (mul_le_mul_iff_right₀ (hα y.1)).mp hbid
  have hs := Tuple.eq_sort_iff.mp (rfl : σ = Tuple.sort f)
  have hv := hs.1 (show u ≤ w from hyx.le)
  change v (a (σ w)) ≤ v (a (σ u)) at hv
  simp only [hu, hw, Equiv.apply_symm_apply] at hv
  have tie : f (σ u) = f (σ w) := by simp [f,hu,hw,hval.antisymm hv]
  have bad := hs.2 u w hyx tie
  rw [hu,hw] at bad
  exact hxy.not_gt bad
