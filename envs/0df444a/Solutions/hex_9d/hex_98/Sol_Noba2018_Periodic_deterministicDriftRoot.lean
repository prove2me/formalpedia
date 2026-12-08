-- Prove2me | solution 1 for Noba2018.Periodic.deterministicDriftRoot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:21:22.078496+00:00
-- url     : https://prove2.me/submissions/03df3e4a-c455-42ee-9b0a-c4bd8840bc4b

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (p : ℝ) (hp : 0 < p)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0) :
    phi L p = p/L.c ∧ L.ψ (phi L p) = p := by
  have hψ (θ : ℝ) : L.ψ θ = L.c*θ := by
    simp [SpectrallyNegativeLevy.ψ,laplaceExponent,hσ,hν]
  have hroot : L.ψ (p/L.c) = p := by
    rw [hψ,mul_comm,div_mul_cancel₀ _ hc.ne']
  have hg : IsGreatest {θ : ℝ | 0 ≤ θ ∧ L.ψ θ = p} (p/L.c) := by
    refine ⟨⟨div_nonneg hp.le hc.le,hroot⟩,?_⟩
    rintro θ ⟨hθ,hθeq⟩
    rw [hψ,mul_comm] at hθeq
    exact (le_div_iff₀ hc).mpr hθeq.le
  have hφ : phi L p = p/L.c := hg.csSup_eq
  exact ⟨hφ,by rw [hφ,hroot]⟩

#print axioms solution
