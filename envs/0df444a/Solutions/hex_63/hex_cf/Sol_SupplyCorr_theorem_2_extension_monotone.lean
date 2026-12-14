-- Prove2me | solution 1 for SupplyCorr.theorem_2_extension_monotone
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:23.449556+00:00
-- url     : https://prove2.me/submissions/14030827-e54a-418d-aa9d-b24ebc39e3a3

import Mathlib
import Definitions.hex_0a.hex_da.Def_SupplyCorr_Model

open Matrix SupplyCorr

private theorem supplied_optimal {N : ℕ} {y : (Fin N → ℝ) → Set (Fin N → ℝ)}
    (hsup : LawOfSupply y) (hhom : IsHomogeneousZero y) {p z : Fin N → ℝ}
    (hz : z ∈ y p) : z ∈ optSet (closure (convexHull ℝ (image y))) p := by
  refine ⟨subset_closure (subset_convexHull ℝ (image y) ⟨p, hz⟩), ?_⟩
  -- Compare with any supplied plan at prices scaled down to zero.
  have hbound : image y ⊆ {w | p ⬝ᵥ w ≤ p ⬝ᵥ z} := by
    rintro w ⟨q, hw⟩
    have hpos : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | 0 ≤ (p - t • q) ⬝ᵥ (z - w)} := by
      intro t ht
      exact hsup p (t • q) z w hz (by rwa [hhom q t ht])
    have hclosed : IsClosed {t : ℝ | 0 ≤ (p - t • q) ⬝ᵥ (z - w)} :=
      isClosed_le continuous_const (by fun_prop)
    have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
    have h := closure_minimal hpos hclosed hzero
    simpa only [Set.mem_ofPred_eq, zero_smul, sub_zero, dotProduct_sub, sub_nonneg] using h
  -- This profit bound defines a closed convex half-space.
  have hlin : IsLinearMap ℝ (fun w => p ⬝ᵥ w) :=
    ⟨fun u v => dotProduct_add p u v, fun t w => dotProduct_smul t p w⟩
  exact closure_minimal (convexHull_min hbound (convex_halfSpace_le hlin _))
    (isClosed_le (continuous_const.dotProduct continuous_id) continuous_const)

theorem solution {N : ℕ} (y : (Fin N → ℝ) → Set (Fin N → ℝ))
    (hsup : LawOfSupply y) (hhom : IsHomogeneousZero y) (pstar zstar : Fin N → ℝ)
    (hopt : zstar ∈ optSet (closure (convexHull ℝ (image y))) pstar) :
    IsMonotoneSet (graph y ∪ {(zstar, pstar)}) ∧
      (zstar ∉ y pstar → graph y ⊂ graph y ∪ {(zstar, pstar)}) := by
  have hall : ∀ a ∈ graph y ∪ {(zstar, pstar)},
      a.1 ∈ optSet (closure (convexHull ℝ (image y))) a.2 := by
    intro a ha
    rcases ha with ha | ha
    · exact supplied_optimal hsup hhom ha
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact hopt
  constructor
  · intro a ha b hb
    obtain ⟨haY, hmaxa⟩ := hall a ha
    obtain ⟨hbY, hmaxb⟩ := hall b hb
    rw [dotProduct_comm, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    exact sub_nonneg.mpr ((sub_nonpos.mpr (hmaxb _ haY)).trans (sub_nonneg.mpr (hmaxa _ hbY)))
  · intro hnew
    refine ⟨Set.subset_union_left, fun h => hnew ?_⟩
    exact h (show (zstar, pstar) ∈ graph y ∪ {(zstar, pstar)} from Or.inr rfl)
