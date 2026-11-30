-- Prove2me | solution 1 for PvsNP.low_weight_probe_unit
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:26:30.558687+00:00
-- url     : https://prove2.me/submissions/51f30446-8cb6-4979-a57d-27d319492b69

import Mathlib

set_option autoImplicit false

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℕ) (target probe : Finset I) (small : probe.card ≤ r) :
    (if target ⊆ probe then
      ∑ u ∈ ((Finset.univ \ target).powerset.filter (fun u => u.card ≤ r - target.card)),
        (if u ⊆ probe then (1 : ZMod 2) else 0)
     else 0) = (if probe = target then 1 else 0) := by
  classical
  by_cases contained : target ⊆ probe
  · have filtered :
        (((Finset.univ \ target).powerset.filter (fun u => u.card ≤ r - target.card)).filter
          (fun u => u ⊆ probe)) = (probe \ target).powerset := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨disjoint, _⟩, inProbe⟩ i inTerm
        exact Finset.mem_sdiff.mpr ⟨inProbe inTerm, (Finset.mem_sdiff.mp (disjoint inTerm)).2⟩
      · intro inRest
        have bound := Finset.card_le_card inRest
        rw [Finset.card_sdiff_of_subset contained] at bound
        exact ⟨⟨fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          (Finset.mem_sdiff.mp (inRest hi)).2⟩, bound.trans (Nat.sub_le_sub_right small _)⟩,
          fun _ hi => (Finset.mem_sdiff.mp (inRest hi)).1⟩
    rw [if_pos contained, ← Finset.sum_filter, filtered]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset, Nat.cast_pow]
    by_cases equal : probe = target
    · subst probe
      simp
    · have positive : 0 < (probe \ target).card := by
        rw [Finset.card_sdiff_of_subset contained]
        exact Nat.sub_pos_of_lt (Finset.card_lt_card (ssubset_of_ne_of_subset (Ne.symm equal) contained))
      rw [if_neg equal]
      change (2 : ZMod 2) ^ (probe \ target).card = 0
      rw [show (2 : ZMod 2) = 0 by decide, zero_pow (Nat.ne_of_gt positive)]
  · have different : probe ≠ target := fun equal => contained (equal ▸ Finset.Subset.refl _)
    simp [contained, different]

#print axioms solution
