-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actualPhiInverseDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:39:38.807391+00:00
-- url     : https://prove2.me/submissions/24f21872-f0e5-4f12-8c29-dd599056ccc2

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_eb.hex_84.Thm_Noba2018_Periodic_Bridges_positiveRootInverseDerivative
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_8a.hex_4c.Thm_AvramDividend_Classical_avram_ws01e_cr_new_levy_psi_hasDerivAt_positive
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) :
    0 < deriv L.ψ (phi L q) ∧ HasDerivAt (phi L) (1/deriv L.ψ (phi L q)) q := by
  have H (p : ℝ) (hp : 0 < p) :=
    Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL p hp
  obtain ⟨_,hD⟩ := avram_ws01e_cr_new_levy_psi_hasDerivAt_positive L (phi L q) (H q hq).1
  exact Noba2018.Periodic.Bridges.positiveRootInverseDerivative L.ψ (phi L) q hq
    (by simp [SpectrallyNegativeLevy.ψ,laplaceExponent])
    (levy_laplace_exponent_convexOn_nonnegative L)
    (fun p hp => ⟨(H p hp).1,(H p hp).2.1.1.2,(H p hp).2.2⟩) hD.differentiableAt
