-- Prove2me | solution 1 for SU2Eposic.Extreme.proposition_2_21
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:07.006825+00:00
-- url     : https://prove2.me/submissions/9e609040-a6cb-40be-8527-56fc2cd3aa37

import Mathlib
import Definitions.hex_b3.hex_a8.Def_SU2Eposic_Extreme_Setup

open SU2Eposic.Extreme

theorem solution (r m : ℕ) :
    EC r m = {Φ | ∃ l : ℕ, l ≤ min r m ∧ Φ = eposic r m (r + m - 2 * l) (m - l)} := by
  apply Set.ext
  intro Φ
  simp only [EC, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, h, hr, hm, hn, hΦ⟩
    refine ⟨m - h, by omega, ?_⟩
    rw [show r + m - 2 * (m - h) = n by omega, show m - (m - h) = h by omega]
    exact hΦ
  · rintro ⟨l, hl, hΦ⟩
    exact ⟨r + m - 2 * l, m - l, by omega, by omega, by omega, hΦ⟩
