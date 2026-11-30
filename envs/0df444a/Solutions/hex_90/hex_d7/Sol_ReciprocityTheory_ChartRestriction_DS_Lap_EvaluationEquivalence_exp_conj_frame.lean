-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.exp_conj_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:26:18.251012+00:00
-- url     : https://prove2.me/submissions/cdaa096e-c911-491c-a2fd-34146e099951

import Definitions.hex_97.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SIntEquiv
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
import Definitions.hex_a5.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Central
import Definitions.hex_7b.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHC
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_31.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_BlockEmbeddingSkewHermitian
import Theorems.hex_af.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N TransportGeo
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
theorem _root_.solution {g₀ : Mat k r} (hg : g₀ ∈ UH (Hpk k r)) (Y : Mat k r) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (g₀ * Y * g₀⁻¹)) = g₀ * NormedSpace.exp ((t : ℂ) • Y) * g₀⁻¹ := by
  rw [← Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det g₀).mpr (uh_det hg)), Matrix.mul_smul,
    Matrix.smul_mul]
end ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
