-- Prove2me | solution 1 for SupplyCorr.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:13.133592+00:00
-- url     : https://prove2.me/submissions/6e636ec7-d266-4cc1-b394-d7452d82a982

import Mathlib
import Definitions.hex_0a.hex_da.Def_SupplyCorr_Model

open Matrix SupplyCorr

theorem solution {N : ℕ} (y : (Fin N → ℝ) → Set (Fin N → ℝ))
    (hsup : LawOfSupply y) (hhom : IsHomogeneousZero y) :
    IsRationalizable y := by
  by_cases hne : (SupplyCorr.image y).Nonempty
  · refine ⟨closedConvexHull ℝ (SupplyCorr.image y), hne.mono subset_closedConvexHull,
      convex_closedConvexHull, isClosed_closedConvexHull, ?_⟩
    intro p z hz
    refine ⟨subset_closedConvexHull (show z ∈ SupplyCorr.image y from ⟨p, hz⟩), ?_⟩
    -- The half-space of plans no more profitable than z contains every supplied plan.
    have hbound : SupplyCorr.image y ⊆ {w | p ⬝ᵥ w ≤ p ⬝ᵥ z} := by
      rintro w ⟨q, hw⟩
      have hpos : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | 0 ≤ (p - t • q) ⬝ᵥ (z - w)} := by
        intro t ht
        exact hsup p (t • q) z w hz (by rwa [hhom q t ht])
      have hclosed : IsClosed {t : ℝ | 0 ≤ (p - t • q) ⬝ᵥ (z - w)} :=
        isClosed_le continuous_const
          ((continuous_const.sub (continuous_id.smul continuous_const)).dotProduct continuous_const)
      have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
      have h : 0 ≤ (p - (0 : ℝ) • q) ⬝ᵥ (z - w) := closure_minimal hpos hclosed hzero
      simpa only [zero_smul, sub_zero, dotProduct_sub, sub_nonneg, Set.mem_ofPred_eq] using h
    have hlin : IsLinearMap ℝ (fun w => p ⬝ᵥ w) :=
      ⟨dotProduct_add p, fun t w => dotProduct_smul t p w⟩
    exact fun _ hw => closedConvexHull_min hbound (convex_halfSpace_le hlin _)
      (isClosed_le (continuous_const.dotProduct continuous_id) continuous_const) hw
  · refine ⟨{0}, Set.singleton_nonempty _, convex_singleton _, isClosed_singleton, ?_⟩
    intro p z hz
    exact (hne ⟨z, p, hz⟩).elim
