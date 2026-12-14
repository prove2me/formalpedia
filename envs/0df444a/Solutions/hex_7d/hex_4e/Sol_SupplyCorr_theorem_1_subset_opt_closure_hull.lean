-- Prove2me | solution 1 for SupplyCorr.theorem_1_subset_opt_closure_hull
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:11.26689+00:00
-- url     : https://prove2.me/submissions/1c749d0c-3052-4546-b67d-508c847ea476

import Mathlib
import Definitions.hex_0a.hex_da.Def_SupplyCorr_Model

open Matrix SupplyCorr

theorem solution {N : ℕ} (y : (Fin N → ℝ) → Set (Fin N → ℝ))
    (hsup : LawOfSupply y) (hhom : IsHomogeneousZero y) :
    ∀ p, y p ⊆ optSet (closure (convexHull ℝ (image y))) p := by
  intro p z hz
  refine ⟨subset_closure (subset_convexHull ℝ (image y) ⟨p, hz⟩), ?_⟩
  let H := {w : Fin N → ℝ | p ⬝ᵥ w ≤ p ⬝ᵥ z}
  have him : image y ⊆ H := by
    rintro w ⟨q, hw⟩
    have hpos : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | 0 ≤ (p - t • q) ⬝ᵥ (z - w)} := by
      intro t ht
      exact hsup p (t • q) z w hz (by rwa [hhom q t ht])
    have hclosed : IsClosed {t : ℝ | 0 ≤ (p - t • q) ⬝ᵥ (z - w)} :=
      isClosed_le continuous_const (by fun_prop)
    have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      simp [closure_Ioi]
    simpa only [H, Set.mem_ofPred_eq, zero_smul, sub_zero, dotProduct_sub, sub_nonneg]
      using closure_minimal hpos hclosed hzero
  have hlin : IsLinearMap ℝ (fun w => p ⬝ᵥ w) :=
    ⟨dotProduct_add p, fun t w => dotProduct_smul t p w⟩
  have hconv : Convex ℝ H := convex_halfSpace_le hlin (p ⬝ᵥ z)
  have hcl : IsClosed H :=
    isClosed_le (continuous_const.dotProduct continuous_id) continuous_const
  intro w hw
  exact closure_minimal (convexHull_min him hconv) hcl hw
