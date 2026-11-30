-- Prove2me | solution 1 for Formalism.L2.Th1.B.Sim.inLam_of_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T10:49:36.673725+00:00
-- url     : https://prove2.me/submissions/1153d67e-9f7a-4d76-a322-bcf3f73a7838

import Mathlib
import Definitions.hex_ab.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementB
import Definitions.hex_10.hex_d8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_OneAddMulDerivLogSubst
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_42.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_SimeqPadicIntegers
import Theorems.hex_45.hex_5b.Thm_Formalism_L2_Th1_B_Sim_integral_of_sq
import Theorems.hex_82.hex_e8.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_inLam_add
import Theorems.hex_0b.hex_9c.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_inLam_neg
import Theorems.hex_a5.hex_fb.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_inLam_nsmul
import Theorems.hex_d9.hex_51.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_inLam_zero
import Theorems.hex_68.hex_b1.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_integral_of_mul_eq_one
import Theorems.hex_63.hex_63.Thm_Formalism_L2_Th1_B_constantCoeff_fExp
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Sim
open Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.HermitianLattices.ExpSeriesBivariate (InLam)
open Formalism.HermitianLattices.ExpSeriesBivariate.ExpSeriesAddition (inLam_zero inLam_add inLam_neg inLam_nsmul integral_of_mul_eq_one)
variable {K ι : Type} [NormedField K] [CharZero K]
namespace Formalism.L2.Th1.B.Sim
theorem _root_.solution [IsUltrametricDist K] {f : MvPowerSeries ι K} (h2 : ‖(2 : K)‖ = 1)
    (hf : InLam (2 * f)) : InLam f := by
  have h0 : MvPowerSeries.constantCoeff f = 0 := by
    have h := hf.1
    rw [map_mul, map_ofNat] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  refine ⟨h0, integral_of_sq h2 (constantCoeff_fExp h0) ?_⟩
  have h := hf.2
  rw [two_mul] at h
  have e : fExp (f + f) = fExp f * fExp f := fExp_add h0 h0
  exact e ▸ h
end Formalism.L2.Th1.B.Sim
