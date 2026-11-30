-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.tmA_frob_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:21.859033+00:00
-- url     : https://prove2.me/submissions/98a1f495-df98-4e8f-ac73-6ab83e9e4fbe

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_03.hex_32.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TmASmSum
import Definitions.hex_92.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmAContDiffMulLeft
import Theorems.hex_8f.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_mul_inv
import Theorems.hex_a6.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_frob_mul
import Theorems.hex_61.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_one_le_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution {x₀ g : Matrix (Fin n) (Fin n) ℂ} (hx₀ : Formalism.REAL.inUJ ε x₀) (hg : Formalism.REAL.inUJ ε g)
    (a₀ : Fin n) {a : ℝ} (ha : 0 ≤ a) : frob (x₀⁻¹ * g) ^ (-a) ≤ frob x₀ ^ a * frob g ^ (-a) := by
  have hX := tmA_one_le_frob hx₀ a₀
  have hG := tmA_one_le_frob hg a₀
  have hle : frob g ≤ frob x₀ * frob (x₀⁻¹ * g) := by
    calc frob g = frob (x₀ * (x₀⁻¹ * g)) := by rw [← Matrix.mul_assoc, tmA_mul_inv hx₀, Matrix.one_mul]
      _ ≤ _ := tmA_frob_mul _ _
  have hq : frob g / frob x₀ ≤ frob (x₀⁻¹ * g) := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc frob (x₀⁻¹ * g) ^ (-a) ≤ (frob g / frob x₀) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) (by linarith)) hq (by linarith)
    _ = frob x₀ ^ a * frob g ^ (-a) := by
        rw [Real.div_rpow (by linarith) (by linarith), Real.rpow_neg (by linarith : (0:ℝ) ≤ frob x₀)]
        field_simp
end ReciprocityTheory.ChartRestriction.DS.Lap
