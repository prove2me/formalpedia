-- Prove2me | solution 1 for CVQKD.Discrete.bargmann_tilt
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:59.095343+00:00
-- url     : https://prove2.me/submissions/f337384b-0b52-4be5-a773-0e5c0965b5ef

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Theorems.hex_5a.hex_e1.Thm_CVQKD_Discrete_bargmann_tilt_coherent

noncomputable section

/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z : ℂ) (v : Mode) :
    bargmann z (tiltEffect d w g v) =
      Complex.exp (-(g : ℂ) + ((z + conj w) / d) * w) / d *
        bargmann ((z + conj w) / d) v := by
  apply oneModeCoherentCombination_denseRange.induction_on (p := fun v =>
    bargmann z (tiltEffect d w g v) =
      Complex.exp (-(g : ℂ) + ((z + conj w) / d) * w) / d *
        bargmann ((z + conj w) / d) v) v
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  intro p
  simp only [oneModeCoherentCombination, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [bargmann_tilt_coherent hd]
  ring
