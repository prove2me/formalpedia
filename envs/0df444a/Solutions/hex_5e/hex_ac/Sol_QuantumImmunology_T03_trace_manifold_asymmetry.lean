-- Prove2me | solution 1 for QuantumImmunology.T03_trace_manifold_asymmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:24:19.072906+00:00
-- url     : https://prove2.me/submissions/a124929c-73a5-4484-a1e1-74c7313e7c3d

theorem solution (alpha beta aff eps : Int)
    (ha : 0 < alpha) (hb : 0 < beta) (haff : 0 < aff) (heps : 0 < eps) :
    alpha * aff * (-eps) < 0 ∧ 0 < beta * aff * eps := by
  have h1 : 0 < alpha * aff := Int.mul_pos ha haff
  have h2 : 0 < beta * aff := Int.mul_pos hb haff
  have h3 : 0 < alpha * aff * eps := Int.mul_pos h1 heps
  have h4 : alpha * aff * (-eps) = -(alpha * aff * eps) := Int.mul_neg (alpha * aff) eps
  refine ⟨by omega, Int.mul_pos h2 heps⟩
