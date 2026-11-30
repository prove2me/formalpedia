-- Prove2me | solution 1 for GlobalTheory.HarmModule.globalize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:02:45.089404+00:00
-- url     : https://prove2.me/submissions/10972583-119d-45da-a7bc-bfec26af59b3

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairKEquivariantOfLieAlgebraCompat
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExp
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_ff.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMatrixUnitStableSubspaceOfExtremalStatement
import Definitions.hex_8b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemISupInfWeightSubmoduleOfDiagonalStableStatement
import Definitions.hex_30.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKilledByLowerNilradicalActBlockDiagonalStatement
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CasimirScalarOnModuleGeneratedKilledByLowerStatement
import Definitions.hex_68.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentredHarishChandraParameterIsParamBlattnerStatement
import Definitions.hex_3d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqCentredHarishChandraParameterSubRhoSqStatement
import Definitions.hex_8b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicMinorProductDeltaExtremalFirstMemberStatement
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicMinorProductDeltaMemHighestWeightSecondStatement
import Definitions.hex_d0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicHighestWeightEqLowestKTypeHighestWeightStatement
import Definitions.hex_22.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubrepClosureAnalyticVectorsStatement
import Definitions.hex_4c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCentralCircleDistinctGradedEigenStatement
import Definitions.hex_91.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHCModuleOfGradedDenseGKStatement
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleCompletionOfGradedIrreducibleGKStatement
import Definitions.hex_5b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpTwoOfCoshDecayUnitaryPQCoverStatement
import Definitions.hex_97.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEquivariantTensorMapOfCyclicCommutingStatement
import Definitions.hex_e9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantInnerFormsProportionalWeightLineStatement
import Definitions.hex_d7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntertwinerMapHighestWeightVectorCompactStatement
import Definitions.hex_5f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactCoverUnHcModuleFiniteDimIrreducibleStatement
import Definitions.hex_bf.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockTensorIntertwinerUniqueAndRangeStatement
import Definitions.hex_bb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleOfWeightLineStatement
import Definitions.hex_44.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHighestWeightVectorOfKStableStatement
import Definitions.hex_ce.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubmoduleStatement
import Definitions.hex_dc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KTypesUnitaryLowestWeightInConeStatement
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockIntertwinerCommutesUnitaryAndExtendsStatement
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowestKTypeOfIrreducibleGeneratedModuleStatement
import Definitions.hex_79.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKTranslate
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_06.hex_35.Thm_GlobalTheory_T_coverUpq_closure_exp_top_and_cartan
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_T_exists_central_circle_distinct_graded_eigen
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_T_exists_subrep_closure_analytic_vectors
import Theorems.hex_45.hex_2e.Thm_GlobalTheory_T_irreducible_completion_of_graded_irreducible_gK
import Theorems.hex_91.hex_aa.Thm_GlobalTheory_T_isHCModule_of_graded_dense_gK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HarmModule
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory GlobalTheory.FockTensor
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
variable {p q : ℕ}
namespace GlobalTheory.HarmModule
theorem _root_.solution (hpq : 1 ≤ p + q) (T : GrpData p q) (πU : URep T) (M : GKMod p q) (E : M.V →ₗ[ℂ] πU.H)
    (hE : Function.Injective E)
    (hder : ∀ Y ∈ upq p q, ∀ x, HasDerivAt (fun t : ℝ => πU.π (T.expt (t • Y)) (E x)) (E (M.act Y x)) 0)
    (hbd : ∀ Y ∈ upq p q, ∀ y, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧
      ∀ k : ℕ, ‖E ((M.act Y ^ k) y)‖ ≤ C * ρ ^ k * (k.factorial : ℝ))
    (hirr : IrrGK M) (N : ℕ → Submodule ℂ M.V) (c : ℚ) (hN : ∀ m, FiniteDimensional ℂ (N m))
    (htop : (⨆ m, N m) = ⊤)
    (heig : ∀ m : ℕ, ∀ x ∈ N m, ∑ i : Fin p, M.act (Eab (Sum.inl i) (Sum.inl i)) x = ((c : ℂ) + m) • x) :
    ∃ (σ : URep T) (j : M.V →ₗ[ℂ] σ.H) (J : σ.H →ₗᵢ[ℂ] πU.H), IrrU σ ∧ IsHCMod σ M j ∧
      Dense (Set.range j) ∧ (∀ x, J (j x) = E x) ∧ ∀ g y, J (σ.π g y) = πU.π g (J y) := by
  obtain ⟨σ, j, J, hd, hJ, hG, hD⟩ := GlobalTheory.T.exists_subrep_closure_analytic_vectors p q T (GlobalTheory.T.coverUpq_closure_exp_top_and_cartan p q hpq T).1 πU M.V M.act E hder hbd
  have hj : Function.Injective j := fun x y h => hE (by rw [← hJ, ← hJ, h])
  obtain ⟨k, hk, lam, hl, hlam⟩ := GlobalTheory.T.exists_central_circle_distinct_graded_eigen p q T σ M j hD N c heig
  exact ⟨σ, j, J, GlobalTheory.T.irreducible_completion_of_graded_irreducible_gK p q T σ M j hj hd hD hirr N k lam hN htop hk hl hlam,
    GlobalTheory.T.isHCModule_of_graded_dense_gK p q hpq T σ M j hj hd hD N k lam hN htop hk hl hlam, hd, hJ, hG⟩
end GlobalTheory.HarmModule
