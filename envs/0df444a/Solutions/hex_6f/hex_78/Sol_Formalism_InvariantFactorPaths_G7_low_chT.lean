-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.low_chT
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:38:42.177488+00:00
-- url     : https://prove2.me/submissions/2245d673-de89-4c91-ae01-c73da69da6bd

import Mathlib
import Definitions.hex_82.hex_76.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_OddLogRelation
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_a4.hex_b8.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_IntegralSubstVector
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_a5.hex_0f.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartB
import Theorems.hex_d1.hex_8a.Thm_Formalism_InvariantFactorPaths_G7_low_pow_mul
import Theorems.hex_91.hex_c5.Thm_Formalism_DworkPowerSeriesWeights_dot_const
import Theorems.hex_e3.hex_27.Thm_Formalism_DworkPowerSeriesWeights_low_subst_of_low
import Theorems.hex_f0.hex_8b.Thm_Formalism_DworkPowerSeriesWeights_substitution_weight_bound
import Theorems.hex_db.hex_c9.Thm_Formalism_FG_SolveVAux_low_add
import Theorems.hex_04.hex_a6.Thm_Formalism_FG_SolveVAux_low_mono
import Theorems.hex_c4.hex_56.Thm_Formalism_FG_SolveVAux_low_mul
import Theorems.hex_07.hex_cf.Thm_Formalism_FG_SolveVAux_low_neg
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow
import Theorems.hex_45.hex_d9.Thm_Formalism_FG_SolveVAux_low_sub
import Theorems.hex_5d.hex_9b.Thm_Formalism_FG_SolveVAux_low_zero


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
open Formalism.DworkPowerSeriesWeights (Integral mvExp low_subst_of_low WtGe MonoWtGe dot dot_const substitution_weight_bound)
open Formalism.FG.SolveVAux (Low low_zero low_mono low_add low_sub low_neg low_mul low_pow low_one_iff)
namespace Formalism.InvariantFactorPaths.G7
theorem _root_.solution {K ι : Type} [Field K] {Y : MvPowerSeries ι K}
    (hY : MvPowerSeries.constantCoeff Y = 0) (U : ℕ → MvPowerSeries ι K) (b a : ℕ) :
    Low a (chT Y U b a) := by
  have hY' : MvPowerSeries.constantCoeff (-Y) = 0 := by rw [map_neg, hY, neg_zero]
  simpa [chT] using low_mul (low_zero (MvPowerSeries.C (((b + a).choose b : ℕ) : K)))
    (low_pow_mul hY' a (U (b + a)))
end Formalism.InvariantFactorPaths.G7
