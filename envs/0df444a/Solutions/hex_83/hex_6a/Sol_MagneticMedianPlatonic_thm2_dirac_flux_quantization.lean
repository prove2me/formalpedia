-- Prove2me | solution 1 for MagneticMedianPlatonic.thm2_dirac_flux_quantization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:59:41.684782+00:00
-- url     : https://prove2.me/submissions/926dd7b6-d137-4914-9611-c3724fd911d0

theorem solution (n e F : Int)
    (htri : 2 * e = 3 * F) (heuler : n - e + F = 2) :
    (F = 2 * n - 4) ∧ (e = 3 * n - 6) ∧ (4 ∣ F ↔ 2 ∣ n) := by
  have hF : F = 2 * n - 4 := by omega
  have he : e = 3 * n - 6 := by omega
  have hiff : 4 ∣ F ↔ 2 ∣ n := by
    rw [hF]
    constructor
    · intro ⟨q, hq⟩
      exact ⟨q + 1, by omega⟩
    · intro ⟨q, hq⟩
      exact ⟨q - 1, by omega⟩
  exact ⟨hF, he, hiff⟩
