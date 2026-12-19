-- Prove2me | solution 1 for ChoresWMMS.exists_alpha_star_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:59:21.674003+00:00
-- url     : https://prove2.me/submissions/1da67e38-f9d7-493e-8d11-f914336792be

import Theorems.hex_19.hex_f9.Thm_ChoresWMMS_alpha_star_minimum
import Theorems.hex_c3.hex_d3.Thm_ChoresWMMS_exists_alpha_wmms

open ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N]
    [Nonempty N] [Fintype M] [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I
      (sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2})) A := by
  obtain ⟨ρs, rs, h1, h2, hmin, -, -⟩ := ChoresWMMS.alpha_star_minimum
  have hleast : IsLeast ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2})
      (ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs)) := by
    refine ⟨⟨(ρs, rs), ⟨h1, h2⟩, rfl⟩, ?_⟩
    rintro a ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact hmin p.1 p.2 hp1 hp2
  rw [hleast.csInf_eq]
  exact ChoresWMMS.exists_alpha_wmms ρs rs h1 h2 I hI
