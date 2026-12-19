-- Prove2me | solution 1 for CVQKD.Discrete.tiltEffect_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:05.821106+00:00
-- url     : https://prove2.me/submissions/23fd2e70-b8ae-44ca-8f66-d1ff8f462a90

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Theorems.hex_12.hex_38.Thm_CVQKD_Discrete_integrable_tiltRank

noncomputable section

/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (tiltEffect d w g).IsPositive := by
  rcases hd with h | ⟨rfl, rfl⟩
  · rw [tiltEffect, if_neg (fun hw => h.ne' hw.1)]
    exact Operator.isPositive_rankOne_integral (integrable_tiltRank h w g)
  · rw [tiltEffect, if_pos ⟨rfl, rfl⟩]
    exact ContinuousLinearMap.isPositive_id.smul_of_nonneg
      (Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le, rfl⟩)
