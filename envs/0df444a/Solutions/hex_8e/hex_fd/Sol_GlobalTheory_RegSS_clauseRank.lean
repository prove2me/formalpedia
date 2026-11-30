-- Prove2me | solution 1 for GlobalTheory.RegSS.clauseRank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:56:20.343833+00:00
-- url     : https://prove2.me/submissions/30ef1962-1eae-411f-b943-729435afc001

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_cf.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorOfSeparableCharpolyFieldStatement
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorSemilocalOfCyclicVectorFieldStatement
import Definitions.hex_d6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorGeneratedAlgebraStructureStatement
import Definitions.hex_ad.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleSelfAdjointPartTensorBijectiveStatement
import Definitions.hex_ca.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleSelfAdjointPartEtaleStatement
import Definitions.hex_89.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTensorCommutantStatement
import Definitions.hex_87.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTensorInvolutionAdjointStatement
import Definitions.hex_64.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleCentralizerPointsOfCommutantAdjStatement
import Definitions.hex_5e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaleTensorQuadraticSplitAlgClosedStatement
import Definitions.hex_39.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitFactorIdempotentsExistStatement
import Definitions.hex_b7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamilyStatement
import Definitions.hex_69.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusLaurentPolynomialPointsStatement
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LaurentPolynomialCharacterIsMonomialStatement
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateFactorPointsSeparateStatement
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralizerSplitRankUpperBoundStatement
import Definitions.hex_eb.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProductFieldsBaseChangeIsFieldIffStatement
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalarsStatement
import Definitions.hex_de.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NontrivialSplitSubtorusNotCentralStatement
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReducedFreeAlgebraTraceFormPerfectStatement
import Definitions.hex_03.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianTraceFormOfTraceFormPerfectStatement
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneSmallMultiplesByCocompactSubgroupStatement
import Definitions.hex_43.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAlgebraAdelicLatticeProofStatement
import Definitions.hex_fd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FieldAdelicUnitTranslateBoundedOfSmallMultiplesStatement
import Definitions.hex_a3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneBoundedOfUnitBoundedOfAdelicLatticeStatement
import Definitions.hex_2b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitTranslateBoundedOfFactorsStatement
import Definitions.hex_d9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentraliserPointsBoundedOfNormOneBoundedStatement
import Definitions.hex_e1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicQuotientCompactOfBoundedMatricesStatement
import Definitions.hex_b1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetRestrictRangeIdempotentMatrixStatement
import Definitions.hex_3d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicQuotientNotCompactOfSplitIdempotentStatement
import Definitions.hex_e0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleOf
import Theorems.hex_35.hex_00.Thm_GlobalTheory_RegSS_exists_prod_fields
import Theorems.hex_0e.hex_e0.Thm_GlobalTheory_RegSS_exists_idemFamily
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_9f.hex_c5.Thm_GlobalTheory_RegSS_UComm_quad
import Theorems.hex_59.hex_08.Thm_GlobalTheory_RegSS_quad_nontrivial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG NumberField GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS
variable {F E : Type} [Field F] [CommRing E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n E} {γ : GL n E}
namespace GlobalTheory.RegSS
theorem _root_.solution [CharZero F] (h1 : SplitIdempotents) (h2 : SubtorusOfIdempotents)
    (h3 : SplitRankUpper) (h4 : TensorFieldIff) (h : IsRegular σ J γ) (hA : ClauseAlg σ J γ)
    (hP : ClausePlus σ J γ) (hC : PointsClause σ J γ) : ClauseRank σ J γ := by
  unfold ClauseRank
  refine ⟨exists_prod_fields _ hP.1, ?_⟩
  intro k K _ _ e
  unfold HasSplitRank
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  ·
    let c := Finite.equivFin {i : Fin k // ¬ IsField (K i ⊗[F] E)}
    obtain ⟨ε, hε⟩ := exists_idemFamily h1 h hP k K e c.symm c.symm.injective
    obtain ⟨A, -⟩ := h2 F E n σ J γ h hA _ ε hε
    exact ⟨A⟩
  · rintro s ⟨A⟩
    exact h3 F E n σ J γ h hP hC k K e s ⟨A⟩
  · intro hn
    obtain ⟨b⟩ := hP.2.1
    obtain ⟨f⟩ := e
    by_contra hk
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨i⟩ := hn
    apply b.ne_zero i
    apply f.injective
    funext j
    exact j.elim0
  · have := quad_nontrivial h.quad
    exact ((AlgEquiv.ofBijective _ hP.2.2).toMulEquiv.isField_congr.symm).trans (h4 F E _ k K e)
end GlobalTheory.RegSS
