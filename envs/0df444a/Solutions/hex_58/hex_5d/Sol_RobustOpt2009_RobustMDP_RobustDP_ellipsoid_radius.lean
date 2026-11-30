-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.ellipsoid_radius
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:44.653432+00:00
-- url     : https://prove2.me/submissions/d0eff628-66f0-4973-80b5-65461e3b6cdb

import Mathlib

open Matrix in
theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) :
    let E : ℝ → Set (Fin n → ℝ) := fun r =>
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ r ^ 2}
    (∀ r r' : ℝ, 0 ≤ r → r ≤ r' → E r ⊆ E r') ∧ E 0 = {q} := by
  intro E
  refine ⟨fun r r' hr hrr p hp => ⟨hp.1, le_trans hp.2 (pow_le_pow_left₀ hr hrr 2)⟩, ?_⟩
  ext p
  simp only [E, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hle⟩
    by_contra hne
    have hx : (p - q) ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hH.dotProduct_mulVec_pos hx
    have heq : star (p - q) ⬝ᵥ (H *ᵥ (p - q)) =
        ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [heq] at hpos
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  · rintro rfl
    refine ⟨hq, ?_⟩
    simp
