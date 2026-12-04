-- Prove2me | solution 1 for GlobalTheory.RowsFinMult.isContRep_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:30:36.390431+00:00
-- url     : https://prove2.me/submissions/fec25ea5-b2c9-4d19-8a38-e68670716bbf

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_bc.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocDecOfDecGap
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativeProperties
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdempotentIntertwinerImagesCuspidalOfLevelStatement
import Definitions.hex_6d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureFundamentalDomainLtOfDeepPointBoundStatement
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointBoundCuspidalIsometricIntertwinerFamilyStatement
import Definitions.hex_6a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRepresentativeBoundedEvaluation
import Definitions.hex_31.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfLe
import Definitions.hex_35.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRowRepresentativesLowestKTypeStatement
import Definitions.hex_37.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeMultiplicityOneCountingHypotheses
import Definitions.hex_d5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqFundamentalDomainInter
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalRowsSpaceDiscreteSeriesCount
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_98.hex_59.Thm_GlobalTheory_ContRepUniq_contRep_unique_linear
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.RowsFinMult
namespace GlobalTheory.RowsFinMult
theorem _root_.solution (B : RowsAut) {ι : Type} (s : Finset ι) (y : ι → B.I.L2 B.μf B.fund)
    (F : ι → B.I.GA → ℂ) (c : ι → ℂ) (h : ∀ i, IsContRep B (y i) (F i)) :
    IsContRep B (∑ i ∈ s, c i • y i) (fun x => ∑ i ∈ s, c i * F i x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · unfold GlobalTheory.Dec.IsContRep
    rw [Finset.sum_empty]
    refine ⟨continuous_const, fun γ _ x => rfl, ?_⟩
    exact Lp.coeFn_zero _ _ _
  · intro a s ha ih
    have e1 : (∑ i ∈ insert a s, c i • y i) = (∑ i ∈ s, c i • y i) + c a • y a := by
      rw [Finset.sum_insert ha, add_comm]
    have e2 : (fun x => ∑ i ∈ insert a s, c i * F i x) =
        (fun x => (∑ i ∈ s, c i * F i x) + c a * F a x) := by
      funext x
      rw [Finset.sum_insert ha, add_comm]
    rw [e1, e2]
    exact (GlobalTheory.ContRepUniq.contRep_unique_linear B).2.1 _ _ _ _ (c a) ih (h a)
end GlobalTheory.RowsFinMult
