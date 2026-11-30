-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_isArithVar_bot_2f30b1dc3624
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:17:32.58288+00:00
-- url     : https://prove2.me/submissions/4cec3f7f-211f-49ed-84df-89d645618180

import Mathlib
import Definitions.hex_32.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassLinesProj
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_27.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassLinesProj
import Theorems.hex_cf.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_ringKrullDim_mring_5914ecd52a7a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.GrassmannianLinesProjective
namespace GroundTheory.Heights₂.Heights.GrassmannianLinesProjective
theorem _root_.solution (m : ℕ) : IsArithVar (⊥ : Ideal (MRing (PBlk (m + 1)))) (m + 1) := by
  refine ⟨⟨()⟩, ⟨Ideal.isPrime_bot, ⟨∅, by simp, by simp⟩, fun _ => ⟨0, ?_⟩⟩, ?_, ?_⟩
  · rw [Ideal.mem_bot]
    exact X_ne_zero _
  · exact Ideal.comap_bot_of_injective _ (C_injective _ _)
  · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), ringKrullDim_mring]
    congr 1
    simp
    omega
end GroundTheory.Heights₂.Heights.GrassmannianLinesProjective
