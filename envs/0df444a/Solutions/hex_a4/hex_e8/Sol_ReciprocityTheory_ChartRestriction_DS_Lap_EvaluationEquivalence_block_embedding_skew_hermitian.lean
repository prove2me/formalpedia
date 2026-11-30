-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.block_embedding_skew_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:24:14.877231+00:00
-- url     : https://prove2.me/submissions/596be508-a2ff-4e72-be72-ed16638a6b12

import Definitions.hex_97.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SIntEquiv
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
import Definitions.hex_a5.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Central
import Definitions.hex_7b.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHC
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_31.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_BlockEmbeddingSkewHermitian
import Theorems.hex_3a.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_H_comm
import Theorems.hex_ef.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_blockW_conjTranspose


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
theorem _root_.solution {A : Matrix (Fin k) (Fin k) ℂ} (hA : Aᴴ = -A) :
    (emb0 k r A)ᴴ * Hpk k r + Hpk k r * emb0 k r A = 0 := by
  have h1 : (emb0 k r A)ᴴ = -emb0 k r A := by
    rw [← map_neg, ← hA]
    show (Formalism.MainNotions.S.blockW k r A - Formalism.MainNotions.S.blockW k r 0)ᴴ = _ - _
    rw [conjTranspose_sub, StandardBasisEmbedding.blockW_conjTranspose, StandardBasisEmbedding.blockW_conjTranspose, conjTranspose_zero]
  have h2 : Hpk k r * emb0 k r A = emb0 k r A * Hpk k r := by
    show Hpk k r * (_ - _) = (_ - _) * Hpk k r
    rw [Matrix.mul_sub, Matrix.sub_mul, StandardBasisEmbedding.H_comm, StandardBasisEmbedding.H_comm]
  rw [h1, h2, Matrix.neg_mul, neg_add_cancel]
end ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
