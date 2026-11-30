-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.DividedPowerNorms.integral_pderiv_lgF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T11:00:08.923152+00:00
-- url     : https://prove2.me/submissions/e956d758-eadd-418d-8e9b-812e24521f6f

import Mathlib
import Definitions.hex_6e.hex_98.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FirstDeriv
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_b3.hex_c7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LocalComponentGL
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_3e.hex_50.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_IntegralPderivLgF
import Theorems.hex_3f.hex_1f.Thm_Formalism_InvariantFactorPaths_G7_DividedPowerNorms_norm_coeff_lgF_mul
import Theorems.hex_4b.hex_e2.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_PhiH_apply
import Theorems.hex_f3.hex_6c.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_C
import Theorems.hex_73.hex_2f.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_add
import Theorems.hex_af.hex_69.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_mul
import Theorems.hex_1b.hex_fe.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_natCast
import Theorems.hex_06.hex_49.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_sub
import Theorems.hex_ac.hex_2b.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_sum
import Theorems.hex_35.hex_4b.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_frob_congr
import Theorems.hex_a6.hex_83.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_int_mul
import Theorems.hex_e0.hex_da.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_int_pow
import Theorems.hex_2d.hex_75.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_sm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open DworkIntegrality (Bd bd_add bd_sub bd_mul bd_C bd_sum int_mul int_pow sm_mul bd_natCast frob_congr
  PhiH PhiH_apply)
open DividedPowerNorms
open Formalism.InvariantFactorPaths.G7.DividedPowerNorms
namespace Formalism.InvariantFactorPaths.G7.DividedPowerNorms
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) (hnp : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    Integral (MvPowerSeries.pderiv (R := K) () (lgF K p : MvPowerSeries Unit K)) := by
  intro n
  rw [MvPowerSeries.coeff_pderiv]
  have h1 : n + Finsupp.single () 1 = Finsupp.single () (n () + 1) := by
    ext
    simp
  have h2 := norm_coeff_lgF_mul (K := K) hp hnp (n () + 1)
  rw [h1]
  rw [PowerSeries.coeff] at h2
  exact_mod_cast h2
end Formalism.InvariantFactorPaths.G7.DividedPowerNorms
