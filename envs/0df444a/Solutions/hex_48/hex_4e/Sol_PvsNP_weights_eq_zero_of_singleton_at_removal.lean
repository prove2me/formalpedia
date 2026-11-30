-- Prove2me | solution 1 for PvsNP.weights_eq_zero_of_singleton_at_removal
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:45:47.777898+00:00
-- url     : https://prove2.me/submissions/815b43fc-cf76-42a0-acf5-e11e5d28bc84

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

theorem solution
    {Row Bucket Weight : Type*} [Fintype Row] [DecidableEq Bucket]
    [AddCommMonoid Weight] (stage : Row → ℕ) (bucket : ℕ → Row → Bucket)
    (weight : Row → Weight)
    (singleton : ∀ i j, stage i ≤ stage j → bucket (stage i) j = bucket (stage i) i → j = i)
    (zeroSums : ∀ level b, ∑ j ∈ Finset.univ.filter (fun j => bucket level j = b), weight j = 0) :
    ∀ i, weight i = 0 := by
  classical
  intro i
  by_contra nonzero
  let active := Finset.univ.filter (fun j => weight j ≠ 0)
  have member : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero⟩
  obtain ⟨first, firstActive, firstMin⟩ := Finset.exists_min_image active stage ⟨i, member⟩
  let firstBucket := Finset.univ.filter (fun j => bucket (stage first) j = bucket (stage first) first)
  have inBucket : first ∈ firstBucket := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have onlyFirst : (∑ j ∈ firstBucket, weight j) = weight first := by
    apply Finset.sum_eq_single_of_mem first inBucket
    intro j sameBucket different
    by_contra otherActive
    have activeMember : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, otherActive⟩
    exact different (singleton first j (firstMin j activeMember) (Finset.mem_filter.mp sameBucket).2)
  exact (Finset.mem_filter.mp firstActive).2 (onlyFirst ▸ zeroSums (stage first) (bucket (stage first) first))
