-- Prove2me | solution 1 for PerfCompQPS.soundness_qma
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:35:02.726052+00:00
-- url     : https://prove2.me/submissions/59a6f99a-7d33-4f3e-85be-bfcf89b69102

import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Definitions.hex_df.hex_5a.Def_QMAPerfectCompleteness_Main_Gates
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_7f.hex_70.Def_QMAPerfectCompleteness_Main_BlockEncoding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.DeriveFintype
import Init.Data.BitVec.Bitblast
import Definitions.hex_f8.hex_35.Def_QMAPerfectCompleteness_Proof_BinaryComposition
import Definitions.hex_d6.hex_39.Def_QMAPerfectCompleteness_Proof_BlockClockCoordinates
import Definitions.hex_5e.hex_f2.Def_QMAPerfectCompleteness_Proof_BlockCompiler
import Definitions.hex_e4.hex_e8.Def_QMAPerfectCompleteness_Proof_BlockCoordinates
import Definitions.hex_41.hex_22.Def_QMAPerfectCompleteness_Proof_BlockEncoding
import Definitions.hex_e5.hex_8e.Def_QMAPerfectCompleteness_Proof_BlockImplements
import Definitions.hex_9d.hex_a6.Def_QMAPerfectCompleteness_Proof_BlockLogicalActions
import Definitions.hex_8d.hex_19.Def_QMAPerfectCompleteness_Proof_BlockLogicalSelect
import Definitions.hex_77.hex_ee.Def_QMAPerfectCompleteness_Proof_BlockProgramPlacement
import Definitions.hex_87.hex_b7.Def_QMAPerfectCompleteness_Proof_BlockStateCoordinates
import Definitions.hex_cb.hex_c9.Def_QMAPerfectCompleteness_Proof_BlockTaggedActions
import Definitions.hex_ac.hex_e6.Def_QMAPerfectCompleteness_Proof_BlockVerifierCoordinates
import Definitions.hex_5a.hex_98.Def_QMAPerfectCompleteness_Proof_BooleanCircuits
import Definitions.hex_d1.hex_76.Def_QMAPerfectCompleteness_Proof_BooleanFraming
import Definitions.hex_95.hex_e1.Def_QMAPerfectCompleteness_Proof_BoundedWriterTM
import Definitions.hex_ce.hex_58.Def_QMAPerfectCompleteness_Proof_CertificateBlockCompilerCorrectness
import Definitions.hex_6c.hex_c6.Def_QMAPerfectCompleteness_Proof_CertificateBlockCorrectness
import Definitions.hex_e7.hex_74.Def_QMAPerfectCompleteness_Proof_CertificateClosingActions
import Definitions.hex_19.hex_4b.Def_QMAPerfectCompleteness_Proof_CertificateClosingCircuit
import Definitions.hex_d6.hex_cf.Def_QMAPerfectCompleteness_Proof_CertificateCoordinates
import Definitions.hex_1c.hex_77.Def_QMAPerfectCompleteness_Proof_CertificateEtaTransport
import Definitions.hex_06.hex_1d.Def_QMAPerfectCompleteness_Proof_CertificateHadamardCoordinates
import Definitions.hex_59.hex_44.Def_QMAPerfectCompleteness_Proof_CertificateHistoryCoordinates
import Definitions.hex_3f.hex_22.Def_QMAPerfectCompleteness_Proof_CertificateHistoryPrograms
import Definitions.hex_7d.hex_8f.Def_QMAPerfectCompleteness_Proof_CertificateInitialization
import Definitions.hex_bc.hex_b3.Def_QMAPerfectCompleteness_Proof_CertificateLogicalSelect
import Definitions.hex_1f.hex_32.Def_QMAPerfectCompleteness_Proof_CertificateMasterHistory
import Definitions.hex_5a.hex_79.Def_QMAPerfectCompleteness_Proof_CertificateMasterLayout
import Definitions.hex_ea.hex_e7.Def_QMAPerfectCompleteness_Proof_CertificateMasterReadout
import Definitions.hex_8d.hex_50.Def_QMAPerfectCompleteness_Proof_CertificateMixture
import Definitions.hex_25.hex_35.Def_QMAPerfectCompleteness_Proof_CertificateOldPrograms
import Definitions.hex_8e.hex_c1.Def_QMAPerfectCompleteness_Proof_CertificatePostCorrectness
import Definitions.hex_0f.hex_f4.Def_QMAPerfectCompleteness_Proof_CertificatePreparation
import Definitions.hex_d2.hex_bd.Def_QMAPerfectCompleteness_Proof_CertificateQuantumTransports
import Definitions.hex_d3.hex_8b.Def_QMAPerfectCompleteness_Proof_CertificateRangeCircuit
import Definitions.hex_dc.hex_95.Def_QMAPerfectCompleteness_Proof_CertificateReadout
import Definitions.hex_2f.hex_0c.Def_QMAPerfectCompleteness_Proof_CertificateStageActions
import Definitions.hex_9e.hex_78.Def_QMAPerfectCompleteness_Proof_CertificateThresholdLayout
import Definitions.hex_dd.hex_76.Def_QMAPerfectCompleteness_Proof_CertificateValidity
import Definitions.hex_22.hex_af.Def_QMAPerfectCompleteness_Proof_CertificateValidityCircuit
import Definitions.hex_c8.hex_97.Def_QMAPerfectCompleteness_Proof_CertificateValidityPreparation
import Definitions.hex_8c.hex_7f.Def_QMAPerfectCompleteness_Proof_CertificateVerifierCoordinates
import Definitions.hex_7b.hex_9b.Def_QMAPerfectCompleteness_Proof_CertificateVerifierLayout
import Definitions.hex_43.hex_da.Def_QMAPerfectCompleteness_Proof_CircuitExprTM
import Definitions.hex_55.hex_42.Def_QMAPerfectCompleteness_Proof_CircuitProvisionalWriter
import Definitions.hex_be.hex_7c.Def_QMAPerfectCompleteness_Proof_CircuitRecipe
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_67.hex_d5.Def_QMAPerfectCompleteness_Proof_ClassTransport
import Definitions.hex_2b.hex_02.Def_QMAPerfectCompleteness_Proof_ClearStacksTM
import Definitions.hex_73.hex_42.Def_QMAPerfectCompleteness_Proof_ClockCircuits
import Definitions.hex_a1.hex_47.Def_QMAPerfectCompleteness_Proof_CoherentAcceptance
import Definitions.hex_e2.hex_59.Def_QMAPerfectCompleteness_Proof_CoherentCertificate
import Definitions.hex_51.hex_3f.Def_QMAPerfectCompleteness_Proof_CoherentReadout
import Definitions.hex_18.hex_3b.Def_QMAPerfectCompleteness_Proof_ComparisonCircuits
import Definitions.hex_b9.hex_b4.Def_QMAPerfectCompleteness_Proof_ConcreteUniformity
import Definitions.hex_f2.hex_f1.Def_QMAPerfectCompleteness_Proof_ConditionalWriterTM
import Definitions.hex_ca.hex_8f.Def_QMAPerfectCompleteness_Proof_ControlCircuits
import Definitions.hex_9e.hex_87.Def_QMAPerfectCompleteness_Proof_CountedWriterLoops
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_36.hex_75.Def_QMAPerfectCompleteness_Proof_CyclicClockMetadata
import Definitions.hex_3f.hex_2c.Def_QMAPerfectCompleteness_Proof_CyclicClockPrefixTM
import Definitions.hex_e3.hex_85.Def_QMAPerfectCompleteness_Proof_CyclicFullMetadata
import Definitions.hex_90.hex_0e.Def_QMAPerfectCompleteness_Proof_CyclicIndexMetadataCorrectness
import Definitions.hex_d1.hex_d9.Def_QMAPerfectCompleteness_Proof_CyclicIndexMetadataIO
import Definitions.hex_87.hex_4c.Def_QMAPerfectCompleteness_Proof_CyclicIndexMetadataTM
import Definitions.hex_8d.hex_a5.Def_QMAPerfectCompleteness_Proof_CyclicMetadataTM
import Definitions.hex_48.hex_84.Def_QMAPerfectCompleteness_Proof_CyclicProvisionalCode
import Definitions.hex_6c.hex_87.Def_QMAPerfectCompleteness_Proof_CyclicRawCompiler
import Definitions.hex_5c.hex_0b.Def_QMAPerfectCompleteness_Proof_CyclicRawCorrectness
import Definitions.hex_8a.hex_74.Def_QMAPerfectCompleteness_Proof_CyclicRawLayout
import Definitions.hex_02.hex_3b.Def_QMAPerfectCompleteness_Proof_CyclicRecipe
import Definitions.hex_0e.hex_ce.Def_QMAPerfectCompleteness_Proof_CyclicRecipeRealization
import Definitions.hex_23.hex_8a.Def_QMAPerfectCompleteness_Proof_CyclicVerifier
import Definitions.hex_56.hex_11.Def_QMAPerfectCompleteness_Proof_Dyadic
import Definitions.hex_73.hex_b1.Def_QMAPerfectCompleteness_Proof_DyadicCompiler
import Definitions.hex_0c.hex_96.Def_QMAPerfectCompleteness_Proof_DyadicEncoding
import Definitions.hex_48.hex_6e.Def_QMAPerfectCompleteness_Proof_DyadicPreservation
import Definitions.hex_e9.hex_8d.Def_QMAPerfectCompleteness_Proof_DynamicBlockCompiler
import Definitions.hex_b9.hex_5f.Def_QMAPerfectCompleteness_Proof_DynamicRangeLayout
import Definitions.hex_ed.hex_77.Def_QMAPerfectCompleteness_Proof_EqualityCircuits
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_38.hex_57.Def_QMAPerfectCompleteness_Proof_FinitePlanCompilerTM
import Definitions.hex_d1.hex_62.Def_QMAPerfectCompleteness_Proof_FixedBlockCopy
import Definitions.hex_b6.hex_38.Def_QMAPerfectCompleteness_Proof_GateCompilation
import Definitions.hex_3a.hex_1c.Def_QMAPerfectCompleteness_Proof_HTCompiler
import Definitions.hex_ec.hex_eb.Def_QMAPerfectCompleteness_Proof_HTCompilerTM
import Definitions.hex_a1.hex_0c.Def_QMAPerfectCompleteness_Proof_HTEncoding
import Definitions.hex_4f.hex_a7.Def_QMAPerfectCompleteness_Proof_HTPreservation
import Definitions.hex_e7.hex_6d.Def_QMAPerfectCompleteness_Proof_HadamardToffoli
import Definitions.hex_81.hex_c1.Def_QMAPerfectCompleteness_Proof_IndexHadamards
import Definitions.hex_af.hex_24.Def_QMAPerfectCompleteness_Proof_InstructionBuffersTM
import Definitions.hex_09.hex_a7.Def_QMAPerfectCompleteness_Proof_PointwiseSetup
import Definitions.hex_10.hex_31.Def_QMAPerfectCompleteness_Proof_PolyTimeComposition
import Definitions.hex_ac.hex_e6.Def_QMAPerfectCompleteness_Proof_RawArithmeticGadgets
import Definitions.hex_cc.hex_1b.Def_QMAPerfectCompleteness_Proof_RawCertificateGadgets
import Definitions.hex_59.hex_ec.Def_QMAPerfectCompleteness_Proof_RawCircuitEncoding
import Definitions.hex_3a.hex_47.Def_QMAPerfectCompleteness_Proof_RawControlGadgets
import Definitions.hex_e1.hex_7a.Def_QMAPerfectCompleteness_Proof_RawG2Gadgets
import Definitions.hex_80.hex_d0.Def_QMAPerfectCompleteness_Proof_RawThresholdGadgets
import Definitions.hex_1c.hex_e1.Def_QMAPerfectCompleteness_Proof_RealSimulation
import Definitions.hex_cf.hex_74.Def_QMAPerfectCompleteness_Proof_RecipeCompositeWriters
import Definitions.hex_b5.hex_2b.Def_QMAPerfectCompleteness_Proof_RecipeGadgets
import Definitions.hex_e8.hex_86.Def_QMAPerfectCompleteness_Proof_RecipeLeafWriter
import Definitions.hex_fe.hex_51.Def_QMAPerfectCompleteness_Proof_RecipeNormalization
import Definitions.hex_8b.hex_5b.Def_QMAPerfectCompleteness_Proof_RecipeSerializerContinuation
import Definitions.hex_80.hex_32.Def_QMAPerfectCompleteness_Proof_RecipeSerializerSetup
import Definitions.hex_9c.hex_4e.Def_QMAPerfectCompleteness_Proof_RecipeSerializerTM
import Definitions.hex_c9.hex_80.Def_QMAPerfectCompleteness_Proof_RecipeVerifierContext
import Definitions.hex_b8.hex_af.Def_QMAPerfectCompleteness_Proof_RecipeWriterContext
import Definitions.hex_26.hex_1f.Def_QMAPerfectCompleteness_Proof_RecountGatesCorrectness
import Definitions.hex_2a.hex_46.Def_QMAPerfectCompleteness_Proof_RecountGatesTM
import Definitions.hex_d8.hex_f4.Def_QMAPerfectCompleteness_Proof_RegisterCopies
import Definitions.hex_ec.hex_91.Def_QMAPerfectCompleteness_Proof_Repetition
import Definitions.hex_34.hex_98.Def_QMAPerfectCompleteness_Proof_RepetitionCircuit
import Definitions.hex_de.hex_70.Def_QMAPerfectCompleteness_Proof_RepetitionCompilerBounds
import Definitions.hex_53.hex_36.Def_QMAPerfectCompleteness_Proof_RepetitionCompilerInterface
import Definitions.hex_0b.hex_f5.Def_QMAPerfectCompleteness_Proof_RepetitionCompilerTM
import Definitions.hex_76.hex_c3.Def_QMAPerfectCompleteness_Proof_RepetitionEncoding
import Definitions.hex_bd.hex_b3.Def_QMAPerfectCompleteness_Proof_RepetitionUniformity
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_2e.hex_42.Def_QMAPerfectCompleteness_Proof_SourceBuffersTM
import Definitions.hex_49.hex_1c.Def_QMAPerfectCompleteness_Proof_SourceInstructionMapper
import Definitions.hex_86.hex_0b.Def_QMAPerfectCompleteness_Proof_SourceWriter
import Definitions.hex_b6.hex_6f.Def_QMAPerfectCompleteness_Proof_SourceWriterBounds
import Definitions.hex_98.hex_96.Def_QMAPerfectCompleteness_Proof_SourceWriterTM
import Definitions.hex_cd.hex_8a.Def_QMAPerfectCompleteness_Proof_StackEmbedding
import Definitions.hex_41.hex_5d.Def_QMAPerfectCompleteness_Proof_StackTransfers
import Definitions.hex_70.hex_6e.Def_QMAPerfectCompleteness_Proof_StreamWriterTM
import Definitions.hex_09.hex_03.Def_QMAPerfectCompleteness_Proof_StructuredStackCode
import Definitions.hex_93.hex_af.Def_QMAPerfectCompleteness_Proof_ThresholdLayout
import Definitions.hex_62.hex_63.Def_QMAPerfectCompleteness_Proof_ThresholdPreparation
import Definitions.hex_d9.hex_b6.Def_QMAPerfectCompleteness_Proof_UnaryDispatch
import Definitions.hex_4d.hex_31.Def_QMAPerfectCompleteness_Proof_UnaryEvaluator
import Definitions.hex_8a.hex_5f.Def_QMAPerfectCompleteness_Proof_UnaryFieldCode
import Definitions.hex_27.hex_68.Def_QMAPerfectCompleteness_Proof_UnaryMetadataArithmetic
import Definitions.hex_41.hex_68.Def_QMAPerfectCompleteness_Proof_UnaryNextPowerCorrectness
import Definitions.hex_48.hex_0f.Def_QMAPerfectCompleteness_Proof_UnaryNextPowerPhases
import Definitions.hex_91.hex_c4.Def_QMAPerfectCompleteness_Proof_UnaryNextPowerTM
import Definitions.hex_38.hex_4c.Def_QMAPerfectCompleteness_Proof_UnaryStackOps
import Definitions.hex_67.hex_5f.Def_QMAPerfectCompleteness_Proof_VariableAddition
import Definitions.hex_eb.hex_45.Def_QMAPerfectCompleteness_Proof_VariableComparison
import Definitions.hex_33.hex_82.Def_QMAPerfectCompleteness_Proof_VariableEquality
import Definitions.hex_21.hex_cd.Def_QMAPerfectCompleteness_Proof_VariableHistoryEquality
import Definitions.hex_bb.hex_c9.Def_QMAPerfectCompleteness_Proof_VerifierAnalysis
import Definitions.hex_af.hex_fb.Def_QMAPerfectCompleteness_Proof_VerifierEncoding
import Theorems.hex_79.hex_81.Thm_QMAPerfectCompleteness_Main_CircuitProof_acceptance_complement_posSemidef
import Theorems.hex_3f.hex_3f.Thm_QMAPerfectCompleteness_Main_ClassTransport_transport
import Theorems.hex_30.hex_32.Thm_QMAPerfectCompleteness_Main_CyclicRecipe_class_reduction
import Theorems.hex_67.hex_e1.Thm_QMAPerfectCompleteness_Main_DyadicCompiler_compileVerifier_acceptanceOperator
import Theorems.hex_a9.hex_76.Thm_QMAPerfectCompleteness_Main_HTCompiler_compileVerifier_acceptanceOperator
import Theorems.hex_6f.hex_56.Thm_QMAPerfectCompleteness_Main_Repetition_CircuitProof_acceptanceOperator_pi
import Definitions.hex_f9.hex_f4.Def_PerfCompQPS_Gates

/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof
namespace QMAPerfectCompleteness.Uniformity.Expansion
end QMAPerfectCompleteness.Uniformity.Expansion
namespace QMAPerfectCompleteness.Main.Certificate
end QMAPerfectCompleteness.Main.Certificate
namespace QMAPerfectCompleteness.Main.BlockComposition
end QMAPerfectCompleteness.Main.BlockComposition
namespace QMAPerfectCompleteness.Main.BlockTransport
end QMAPerfectCompleteness.Main.BlockTransport
namespace QMAPerfectCompleteness.Main.BlockHistoryCoordinates
end QMAPerfectCompleteness.Main.BlockHistoryCoordinates
namespace QMAPerfectCompleteness.Main.BlockHadamardCoordinates
end QMAPerfectCompleteness.Main.BlockHadamardCoordinates
namespace QMAPerfectCompleteness.Main.CoordinateFibers
end QMAPerfectCompleteness.Main.CoordinateFibers
namespace QMAPerfectCompleteness.Main.CertificateClaimBits
end QMAPerfectCompleteness.Main.CertificateClaimBits
namespace QMAPerfectCompleteness.Main.CertificateReadoutEffect
end QMAPerfectCompleteness.Main.CertificateReadoutEffect
namespace QMAPerfectCompleteness.Main.CertificateVerifierEffect
end QMAPerfectCompleteness.Main.CertificateVerifierEffect
namespace QMAPerfectCompleteness.Uniformity.UnaryNatArithmetic
end QMAPerfectCompleteness.Uniformity.UnaryNatArithmetic

/- Inline helpers retained from Solutions.EuclideanStates. -/
section


open Matrix
open scoped ComplexOrder MatrixOrder

namespace QMAPerfectCompleteness.Main.VerifierAnalysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma euclidNorm_nonneg (v : ι → ℂ) : 0 ≤ euclidNorm v := Real.sqrt_nonneg _

lemma euclidNorm_sq (v : ι → ℂ) : euclidNorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)















lemma pureDensity_posSemidef (v : ι → ℂ) : (pureDensity v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma pureDensity_trace [DecidableEq ι] (v : ι → ℂ) :
    (pureDensity v).trace = ((euclidNorm v ^ 2 : ℝ) : ℂ) := by
  rw [pureDensity, Matrix.trace_vecMulVec, euclidNorm_sq]
  simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma pureDensity_trace_one [DecidableEq ι] (v : ι → ℂ) (hv : euclidNorm v = 1) :
    (pureDensity v).trace = 1 := by rw [pureDensity_trace, hv]; norm_num

lemma pureDensity_expectation [DecidableEq ι] (E : Matrix ι ι ℂ) (v : ι → ℂ) :
    (E * pureDensity v).trace = star v ⬝ᵥ (E *ᵥ v) := by
  rw [pureDensity, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]



/-- The trace pairing of positive matrices is nonnegative even when they do not commute. -/
lemma trace_mul_posSemidef_nonneg [DecidableEq ι] (A R : Matrix ι ι ℂ)
    (hA : A.PosSemidef) (hR : R.PosSemidef) : 0 ≤ (A * R).trace.re := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  have hp := (hA.mul_mul_conjTranspose_same S).trace_nonneg
  have ht : (S * A * Sᴴ).trace = (A * (star S * S)).trace := by
    rw [Matrix.trace_mul_cycle, star_eq_conjTranspose, Matrix.trace_mul_comm]
  rw [ht] at hp
  exact (Complex.nonneg_iff.mp hp).1



end QMAPerfectCompleteness.Main.VerifierAnalysis

end

/- Inline helpers retained from Solutions.Cyclic. -/
section


open Matrix
open scoped Kronecker
namespace QMAPerfectCompleteness.Main.CyclicProof

variable {G : GateSet}























open VerifierAnalysis











open scoped ComplexOrder

/-- Positivity of the acceptance operator follows directly from its compression formula. -/
theorem acceptance_posSemidef (V : Verifier G) : V.acceptanceOperator.PosSemidef := by
  have hp : V.acceptProjector.PosSemidef := by
    unfold Verifier.acceptProjector
    apply Matrix.PosSemidef.diagonal
    intro w
    change 0 ≤ (if w V.output then (1 : ℂ) else 0)
    split <;> simp
  have h := hp.conjTranspose_mul_mul_same (V.unitary * V.ancillaZero)
  simpa only [Verifier.acceptanceOperator, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

/-- Soundness bounds every eigenvalue, using a normalized pure eigenstate as the proof. -/
theorem acceptance_eigenvalue_le (V : Verifier G)
    (hno : V.AcceptsAllProofsAtMost (1 / 3)) (i : V.Proof) :
    (acceptance_hermitian V).eigenvalues i ≤ (1 / 3 : ℝ) := by
  let h := acceptance_hermitian V
  let v : V.Proof → ℂ := ⇑(h.eigenvectorBasis i)
  have hv : euclidNorm v = 1 := by
    have hv := h.eigenvectorBasis.orthonormal.1 i
    simpa only [EuclideanSpace.norm_eq, euclidNorm, v] using hv
  have hb := hno (pureDensity v) ⟨pureDensity_posSemidef v, pureDensity_trace_one v hv⟩
  change (V.acceptanceOperator * pureDensity v).trace.re ≤ (1 / 3 : ℝ) at hb
  rw [pureDensity_expectation] at hb
  rw [h.eigenvalues_eq]
  exact hb

open scoped Matrix.Norms.L2Operator

/-- The spectral theorem turns the eigenvalue interval [0,1/3] into a Euclidean operator bound. -/
theorem acceptance_opNorm_le (V : Verifier G)
    (hno : V.AcceptsAllProofsAtMost (1 / 3)) : ‖V.acceptanceOperator‖ ≤ (1 / 3 : ℝ) := by
  let h := acceptance_hermitian V
  rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)).2
  intro i
  change ‖((h.eigenvalues i : ℝ) : ℂ)‖ ≤ (1 / 3 : ℝ)
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ((acceptance_posSemidef V).eigenvalues_nonneg i)]
  exact acceptance_eigenvalue_le V hno i





end QMAPerfectCompleteness.Main.CyclicProof

end

/- Inline helpers retained from Solutions.DiagonalWitness. -/
section


open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QMAPerfectCompleteness.Main.DiagonalProof
open CyclicProof VerifierAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma psd_opNorm_le (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (s : ℝ)
    (hs : 0 ≤ s) (hbound : ∀ i, hA.1.eigenvalues i ≤ s) : ‖A‖ ≤ s := by
  rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hs).2
  intro i
  change ‖((hA.1.eigenvalues i : ℝ) : ℂ)‖ ≤ s
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact hbound i

lemma quadratic_le_of_opNorm_le (A : Matrix ι ι ℂ) (s : ℝ) (hs : ‖A‖ ≤ s)
    (v : ι → ℂ) : (star v ⬝ᵥ (A *ᵥ v)).re ≤ s * euclidNorm v ^ 2 := by
  have hn (w : ι → ℂ) : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ = euclidNorm w := by
    rw [EuclideanSpace.norm_eq]
    rfl
  have hinner := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ ι)
  have hmul := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  change ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤
    ‖A‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ at hmul
  rw [hn, hn] at hmul
  rw [EuclideanSpace.inner_eq_star_dotProduct, hn, hn] at hinner
  change ‖(A *ᵥ v) ⬝ᵥ star v‖ ≤ euclidNorm v * euclidNorm (A *ᵥ v) at hinner
  rw [dotProduct_comm] at hinner
  have hre := Complex.re_le_norm (star v ⬝ᵥ (A *ᵥ v))
  have hb : euclidNorm (A *ᵥ v) ≤ s * euclidNorm v :=
    hmul.trans (mul_le_mul_of_nonneg_right hs (euclidNorm_nonneg v))
  nlinarith [euclidNorm_nonneg v]



















end QMAPerfectCompleteness.Main.DiagonalProof

end

/- Inline helpers retained from Solutions.RealSimulation. -/
section


open Matrix
open scoped ComplexOrder

namespace QMAPerfectCompleteness.Main.RealSimulation

variable {ι κ τ : Type*}







@[simp] theorem realRep_one [DecidableEq ι] : realRep (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨b, i⟩ ⟨c, j⟩
  cases b <;> cases c <;> by_cases h : i = j <;> simp [realRep, Matrix.one_apply, h]

/-- The map is multiplicative, as asserted in the proof of Lemma 3.1. -/
theorem realRep_mul [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) :
    realRep (A * B) = realRep A * realRep B := by
  ext ⟨b, i⟩ ⟨c, j⟩
  cases b <;> cases c <;>
    simp [realRep, Matrix.mul_apply, Fintype.sum_prod_type, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib] <;> ring

/-- Adjoint becomes ordinary real transpose. -/
theorem realRep_conjTranspose (A : Matrix ι κ ℂ) : realRep Aᴴ = (realRep A)ᵀ := by
  ext ⟨b, i⟩ ⟨c, j⟩
  cases b <;> cases c <;> simp [realRep, Matrix.conjTranspose_apply, Complex.star_def]











































@[simp] theorem realRep_sub (A B : Matrix ι κ ℂ) : realRep (A - B) = realRep A - realRep B := by
  ext ⟨b, i⟩ ⟨c, j⟩
  cases b <;> cases c <;> simp [realRep] <;> ring

@[simp] theorem realRep_real_smul (r : ℝ) (A : Matrix ι κ ℂ) :
    realRep ((r : ℂ) • A) = r • realRep A := by
  ext ⟨b, i⟩ ⟨c, j⟩
  cases b <;> cases c <;> simp [realRep, Complex.mul_re, Complex.mul_im] <;> ring





open scoped Kronecker



end QMAPerfectCompleteness.Main.RealSimulation

end

/- Inline helpers retained from Solutions.DyadicCompiler. -/
section


open Matrix
open scoped Kronecker
namespace QMAPerfectCompleteness.Main.DyadicCompiler
open GateCompilation



















































lemma complexRealRep_mul {ι κ τ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) :
    complexRealRep (A * B) = complexRealRep A * complexRealRep B := by
  unfold complexRealRep
  rw [RealSimulation.realRep_mul]
  exact Matrix.map_mul (f := Complex.ofRealHom)

@[simp] lemma complexRealRep_one {ι : Type*} [DecidableEq ι] :
    complexRealRep (1 : Matrix ι ι ℂ) = 1 := by
  simp [complexRealRep]








































































lemma complexRealRep_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℂ) :
    complexRealRep Aᴴ = (complexRealRep A)ᴴ := by
  unfold complexRealRep
  rw [RealSimulation.realRep_conjTranspose]
  ext y x
  simp [Matrix.conjTranspose_apply]



















end QMAPerfectCompleteness.Main.DyadicCompiler

end

/- Inline helpers retained from Solutions.DyadicPreservation. -/
section


open Matrix
open scoped ComplexOrder MatrixOrder
set_option backward.isDefEq.respectTransparency false
namespace QMAPerfectCompleteness.Main.DyadicCompiler
open VerifierAnalysis CyclicProof

/-- The complex-cast real representation preserves positive semidefiniteness. -/
theorem complexRealRep_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : (complexRealRep A).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hB, Matrix.star_eq_conjTranspose, complexRealRep_mul, complexRealRep_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma complexRealRep_trace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (complexRealRep A).trace = (2 : ℂ) * (A.trace.re : ℂ) := by
  simp [Matrix.trace, complexRealRep, RealSimulation.realRep, Fintype.sum_prod_type,
    Complex.re_sum, Complex.ofReal_sum]
  ring

lemma trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ κ ℂ) (e : ι ≃ κ) : (A.submatrix e e).trace = A.trace := by
  exact e.sum_comp (fun i => A i i)



theorem simulatedDensity_state (V : Verifier gatesHP) (ρ : Matrix V.Proof V.Proof ℂ)
    (hρ : V.IsProofState ρ) : (compileVerifier V).IsProofState (simulatedDensity V ρ) := by
  constructor
  · exact ((complexRealRep_posSemidef ρ hρ.1).smul (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ 1/2)).submatrix _
  · calc
      (simulatedDensity V ρ).trace = (((1/2 : ℂ) • complexRealRep ρ)).trace :=
        trace_submatrix_equiv _ (splitProof V.proofQubits)
      _ = 1 := by
        rw [Matrix.trace_smul, complexRealRep_trace, hρ.2]
        norm_num

theorem simulatedDensity_acceptProb (V : Verifier gatesHP) (ρ : Matrix V.Proof V.Proof ℂ) :
    (compileVerifier V).acceptProb (simulatedDensity V ρ) = V.acceptProb ρ := by
  have hm : (compileVerifier V).acceptanceOperator * simulatedDensity V ρ =
      (complexRealRep V.acceptanceOperator * ((1/2 : ℂ) • complexRealRep ρ)).submatrix
        (splitProof V.proofQubits) (splitProof V.proofQubits) := by
    rw [compileVerifier_acceptanceOperator]
    exact Matrix.submatrix_mul_equiv _ _ _ (splitProof V.proofQubits) _
  calc
    (compileVerifier V).acceptProb (simulatedDensity V ρ) =
        (complexRealRep V.acceptanceOperator * ((1/2 : ℂ) • complexRealRep ρ)).trace.re := by
      unfold Verifier.acceptProb
      rw [hm]
      exact congrArg Complex.re (trace_submatrix_equiv _ (splitProof V.proofQubits))
    _ = V.acceptProb ρ := by
      rw [Matrix.mul_smul, ← complexRealRep_mul, Matrix.trace_smul, complexRealRep_trace]
      simp [Verifier.acceptProb]

/-- Exact completeness preservation, for any threshold. -/
theorem compileVerifier_acceptsSome (V : Verifier gatesHP) (c : ℝ)
    (hyes : V.AcceptsSomeProof c) : (compileVerifier V).AcceptsSomeProof c := by
  obtain ⟨ρ,hρ,hc⟩ := hyes
  exact ⟨simulatedDensity V ρ, simulatedDensity_state V ρ hρ,
    by simpa only [simulatedDensity_acceptProb] using hc⟩

lemma complexRealRep_sub {ι κ : Type*} (A B : Matrix ι κ ℂ) :
    complexRealRep (A - B) = complexRealRep A - complexRealRep B := by
  ext i j
  simp [complexRealRep]

lemma complexRealRep_real_smul {ι κ : Type*} (r : ℝ) (A : Matrix ι κ ℂ) :
    complexRealRep ((r : ℂ) • A) = (r : ℂ) • complexRealRep A := by
  unfold complexRealRep
  rw [RealSimulation.realRep_real_smul]
  ext i j
  simp [smul_eq_mul]

/-- The source soundness condition is precisely the operator bound E≤I/3. -/
theorem source_soundness_effect (V : Verifier gatesHP) (hno : V.AcceptsAllProofsAtMost (1/3)) :
    (((1/3 : ℂ) • (1 : Matrix V.Proof V.Proof ℂ)) - V.acceptanceOperator).PosSemidef := by
  have hHerm : (((1/3 : ℂ) • (1 : Matrix V.Proof V.Proof ℂ)) - V.acceptanceOperator).IsHermitian :=
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint (1/3 : ℂ) by simp [IsSelfAdjoint])).sub
      (acceptance_hermitian V)
  have hquad := DiagonalProof.quadratic_le_of_opNorm_le V.acceptanceOperator (1/3)
    (acceptance_opNorm_le V hno)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro v
  apply Complex.nonneg_iff.mpr
  refine ⟨?_, (hHerm.im_star_dotProduct_mulVec_self v).symm⟩
  have hs : star v ⬝ᵥ v = ((euclidNorm v ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_comm]
    simpa [pureDensity, Matrix.trace_vecMulVec] using pureDensity_trace v
  have hb := hquad v
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hs, Complex.mul_re, ← Complex.ofReal_pow] using sub_nonneg.mpr hb

/-- The compiler preserves the operator soundness bound, also on complex superpositions of c. -/
theorem compiled_soundness_effect (V : Verifier gatesHP) (hno : V.AcceptsAllProofsAtMost (1/3)) :
    (((1/3 : ℂ) • (1 : Matrix (compileVerifier V).Proof (compileVerifier V).Proof ℂ)) -
      (compileVerifier V).acceptanceOperator).PosSemidef := by
  have h := (complexRealRep_posSemidef _ (source_soundness_effect V hno)).submatrix
    (splitProof V.proofQubits)
  rw [complexRealRep_sub, show (1/3 : ℂ) = ((1/3 : ℝ) : ℂ) by norm_num,
    complexRealRep_real_smul, complexRealRep_one, Matrix.submatrix_sub,
    Matrix.submatrix_smul] at h
  simpa [Matrix.submatrix_one_equiv, ← compileVerifier_acceptanceOperator] using h

/-- Exact soundness preservation for arbitrary mixed proofs, including entanglement with c. -/
theorem compileVerifier_acceptsAll (V : Verifier gatesHP)
    (hno : V.AcceptsAllProofsAtMost (1/3)) :
    (compileVerifier V).AcceptsAllProofsAtMost (1/3) := by
  intro ρ hρ
  have h := trace_mul_posSemidef_nonneg _ ρ (compiled_soundness_effect V hno) hρ.1
  change ((compileVerifier V).acceptanceOperator * ρ).trace.re ≤ (1/3 : ℝ)
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, hρ.2] at h
  norm_num at h
  linarith

end QMAPerfectCompleteness.Main.DyadicCompiler

end

/- Inline helpers retained from Solutions.Repetition. -/
section


open Matrix
open scoped Kronecker ComplexOrder
namespace QMAPerfectCompleteness.Main.Repetition
open VerifierAnalysis DiagonalProof CyclicProof

universe u









variable {ι : Type u} [Fintype ι] [DecidableEq ι]

lemma tensorPower_posSemidef (E : Matrix ι ι ℂ) (hE : E.PosSemidef) (n : ℕ) :
    (tensorPower E n).PosSemidef := by
  induction n with
  | zero => exact Matrix.PosSemidef.one
  | succ n ih => exact hE.kronecker ih

lemma tensorPower_trace (E : Matrix ι ι ℂ) (n : ℕ) :
    (tensorPower E n).trace = E.trace ^ n := by
  induction n with
  | zero => simp [tensorPower, RepeatedIndex]
  | succ n ih => rw [tensorPower, Matrix.trace_kronecker, ih, pow_succ']

lemma tensorPower_mul (E F : Matrix ι ι ℂ) (n : ℕ) :
    tensorPower E n * tensorPower F n = tensorPower (E*F) n := by
  induction n with
  | zero => simp [tensorPower]
  | succ n ih =>
    simp only [tensorPower]
    rw [← Matrix.mul_kronecker_mul, ih]

lemma tensorPower_pairing (E ρ : Matrix ι ι ℂ) (n : ℕ) :
    (tensorPower E n * tensorPower ρ n).trace = (E*ρ).trace ^ n := by
  rw [tensorPower_mul, tensorPower_trace]

/-- Positivity bounds tensor products even for entangled inputs. -/
lemma tensor_upper {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix ι ι ℂ) (F : Matrix κ κ ℂ) (s t : ℝ)
    (hE : E.PosSemidef) (ht : 0 ≤ t)
    (hEs : ((s : ℂ) • 1 - E).PosSemidef)
    (hFt : ((t : ℂ) • 1 - F).PosSemidef) :
    (((s*t : ℝ) : ℂ) • 1 - E ⊗ₖ F).PosSemidef := by
  have hT : ((t : ℂ) • (1 : Matrix κ κ ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast ht : (0 : ℂ) ≤ t)
  have hp := (hEs.kronecker hT).add (hE.kronecker hFt)
  have heq : (((s*t : ℝ) : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ) - E ⊗ₖ F) =
      (((s : ℂ) • 1 - E) ⊗ₖ ((t : ℂ) • 1)) + E ⊗ₖ ((t : ℂ) • 1 - F) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hij, hab, Prod.mk.injEq] <;> ring
  rw [heq]
  exact hp

lemma tensorPower_upper (E : Matrix ι ι ℂ) (s : ℝ) (hs : 0 ≤ s)
    (hE : E.PosSemidef) (hEs : ((s : ℂ) • 1 - E).PosSemidef) (n : ℕ) :
    (((s ^ n : ℝ) : ℂ) • 1 - tensorPower E n).PosSemidef := by
  induction n with
  | zero => simpa [tensorPower] using (Matrix.PosSemidef.zero (n := RepeatedIndex ι 0) (R := ℂ))
  | succ n ih =>
    simpa [tensorPower, pow_succ'] using tensor_upper E (tensorPower E n) s (s^n)
      hE (pow_nonneg hs n) hEs ih

/-- A PSD upper bound controls every density matrix on the whole tensor space. -/
lemma mixed_upper_of_posSemidef (E : Matrix ι ι ℂ) (s : ℝ)
    (hEs : ((s : ℂ) • 1 - E).PosSemidef)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (E*ρ).trace.re ≤ s := by
  have hp := trace_mul_posSemidef_nonneg _ ρ hEs hρ
  simpa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, htrace] using hp

/-- Density-matrix soundness implies an operator upper bound, via pure eigenstates. -/
lemma upper_of_all_states [Nonempty ι] (E : Matrix ι ι ℂ) (hE : E.PosSemidef) (s : ℝ)
    (hs : 0 ≤ s)
    (hbound : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → ρ.trace = 1 → (E*ρ).trace.re ≤ s) :
    ((s : ℂ) • 1 - E).PosSemidef := by
  have heigen (i : ι) : hE.1.eigenvalues i ≤ s := by
    let v : ι → ℂ := ⇑(hE.1.eigenvectorBasis i)
    have hv : euclidNorm v = 1 := by
      have hv := hE.1.eigenvectorBasis.orthonormal.1 i
      simpa only [EuclideanSpace.norm_eq, euclidNorm, v] using hv
    have hb := hbound (pureDensity v) (pureDensity_posSemidef v) (pureDensity_trace_one v hv)
    rw [pureDensity_expectation] at hb
    rw [hE.1.eigenvalues_eq]
    exact hb
  have hop := psd_opNorm_le E hE s hs heigen
  have hHerm : ((s : ℂ) • (1 : Matrix ι ι ℂ) - E).IsHermitian :=
    (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub hE.1
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro v
  have hq := quadratic_le_of_opNorm_le E s hop v
  have hself : star v ⬝ᵥ v = ((euclidNorm v ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_comm]
    simpa [pureDensity, Matrix.trace_vecMulVec] using pureDensity_trace v
  apply Complex.nonneg_iff.mpr
  constructor
  · simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, hself, ← Complex.ofReal_pow] using sub_nonneg.mpr hq
  · exact (hHerm.im_star_dotProduct_mulVec_self v).symm

lemma trace_pairing_real (E ρ : Matrix ι ι ℂ) (hE : E.IsHermitian) (hρ : ρ.IsHermitian) :
    (E*ρ).trace.im = 0 := by
  have hstar : star (E*ρ).trace = (E*ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE.eq, hρ.eq,
      Matrix.trace_mul_comm]
  have hi := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

/-- Perfect completeness is witnessed by tensor products of the honest state. -/
lemma tensorPower_perfect (E ρ : Matrix ι ι ℂ) (hE : E.PosSemidef) (hρ : ρ.PosSemidef)
    (htrace : ρ.trace = 1) (haccept : (E*ρ).trace = 1) (n : ℕ) :
    (tensorPower ρ n).PosSemidef ∧ (tensorPower ρ n).trace = 1 ∧
      (tensorPower E n * tensorPower ρ n).trace = 1 := by
  refine ⟨tensorPower_posSemidef ρ hρ n, ?_, ?_⟩
  · rw [tensorPower_trace, htrace, one_pow]
  · rw [tensorPower_pairing, haccept, one_pow]

/-- Soundness s becomes s^n for arbitrary, possibly entangled, n-copy density matrices. -/
theorem tensorPower_soundness [Nonempty ι] (E : Matrix ι ι ℂ) (hE : E.PosSemidef)
    (s : ℝ) (hs : 0 ≤ s)
    (hbound : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → ρ.trace = 1 → (E*ρ).trace.re ≤ s)
    (n : ℕ) (ρ : Matrix (RepeatedIndex ι n) (RepeatedIndex ι n) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (tensorPower E n * ρ).trace.re ≤ s ^ n := by
  exact mixed_upper_of_posSemidef _ _
    (tensorPower_upper E s hs hE (upper_of_all_states E hE s hs hbound) n) ρ hρ htrace

/-- Pointwise parallel repetition for an actual verifier's acceptance effect. -/
theorem verifier_repetition_semantics {G : GateSet} (V : Verifier G) (s : ℝ) (hs : 0 ≤ s)
    (hyes : V.AcceptsSomeProof 1) (hno : V.AcceptsAllProofsAtMost s) (n : ℕ) :
    (∃ ρ : Matrix (RepeatedIndex V.Proof n) (RepeatedIndex V.Proof n) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ (tensorPower V.acceptanceOperator n * ρ).trace = 1) ∧
    (∀ ρ : Matrix (RepeatedIndex V.Proof n) (RepeatedIndex V.Proof n) ℂ,
      ρ.PosSemidef → ρ.trace = 1 → (tensorPower V.acceptanceOperator n * ρ).trace.re ≤ s ^ n) := by
  constructor
  · obtain ⟨ρ, hρ, hc⟩ := hyes
    have hupper := mixed_upper_of_posSemidef V.acceptanceOperator 1
      (by simpa using CircuitProof.acceptance_complement_posSemidef V) ρ hρ.1 hρ.2
    have haccept : (V.acceptanceOperator*ρ).trace = 1 := by
      apply Complex.ext
      · change (V.acceptanceOperator*ρ).trace.re = 1
        change 1 ≤ (V.acceptanceOperator*ρ).trace.re at hc
        linarith
      · simpa using trace_pairing_real _ _ (acceptance_hermitian V) hρ.1.1
    exact ⟨tensorPower ρ n, tensorPower_perfect _ _ (acceptance_posSemidef V) hρ.1 hρ.2 haccept n⟩
  · intro ρ hρ htrace
    exact tensorPower_soundness _ (acceptance_posSemidef V) s hs
      (fun ρ hp ht => hno ρ ⟨hp,ht⟩) n ρ hρ htrace

/-- The fixed repetition count used in the paper's final amplification. -/
lemma repetition_count_576 : ((1 : ℝ) - 1 / 576) ^ 576 ≤ 1 / 2 := by
  have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 575) 576
  rw [show (1 : ℝ) + 1 / 575 = 576 / 575 by norm_num] at h
  have h2 : (2 : ℝ) ≤ (576 / 575 : ℝ) ^ 576 :=
    (by norm_num : (2 : ℝ) ≤ 1 + (576 : ℕ) * (1 / 575)).trans h
  have hi : ((576 / 575 : ℝ) ^ 576)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
  rw [← inv_pow, show (576 / 575 : ℝ)⁻¹ = 1 - 1 / 576 by norm_num,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hi
  exact hi

/-! ## Concrete gate list for repetition

The proof wires of the copies come first; each copy's ancillas follow, then n+1 prefix-AND flags.
No certificate or proof measurements occur between the copies. The final flag is the output.
-/

namespace Circuit

































end Circuit

end QMAPerfectCompleteness.Main.Repetition

end

/- Inline helpers retained from Solutions.RepetitionCircuit. -/
section


open Matrix
open scoped Kronecker ComplexOrder

set_option backward.isDefEq.respectTransparency false
namespace QMAPerfectCompleteness.Main.Repetition.CircuitProof
open Circuit ReversibleGadgets VerifierAnalysis








































/-! Generic finite tensor matrices on function-indexed copy registers. -/



































































universe u



lemma tensorPower_entry {α : Type u} [Fintype α] [DecidableEq α] (E : Matrix α α ℂ)
    (n : ℕ) (x y : RepeatedIndex α n) :
    tensorPower E n x y =
      piMatrix (fun _ : Fin n => E) (tensorIndexEquiv α n x) (tensorIndexEquiv α n y) := by
  induction n with
  | zero =>
    cases x
    cases y
    simp [tensorPower, piMatrix]
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    simp only [tensorPower, Matrix.kroneckerMap_apply, tensorIndexEquiv, piMatrix,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ih]
    rfl



/-- Exact acceptance-operator bridge to the tensor power used in semantic soundness. -/
theorem acceptanceOperator_tensorPower (V : Verifier gatesG2) (n : ℕ) :
    (Circuit.verifier V n).acceptanceOperator =
      (tensorPower V.acceptanceOperator n).submatrix (proofTensorEquiv V n) (proofTensorEquiv V n) := by
  rw [acceptanceOperator_pi]
  ext p q
  simp only [Matrix.submatrix_apply, tensorPower_entry, proofTensorEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  all_goals rfl

lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace := by
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply] using
    e.sum_comp (fun b => M b b)

lemma trace_pairing_submatrix {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (E : Matrix β β ℂ) (ρ : Matrix α α ℂ) :
    (E.submatrix e e * ρ).trace = (E * ρ.submatrix e.symm e.symm).trace := by
  have hρ : (ρ.submatrix e.symm e.symm).submatrix e e = ρ := by
    ext p q
    simp
  calc
    _ = ((E * ρ.submatrix e.symm e.symm).submatrix e e).trace := by
      rw [← Matrix.submatrix_mul_equiv _ _ e e e, hρ]
    _ = _ := trace_submatrix_equiv e _

/-- The concrete repeated G₂ verifier preserves perfect completeness. -/
theorem verifier_completeness (V : Verifier gatesG2) (n : ℕ) (hyes : V.AcceptsSomeProof 1) :
    (Circuit.verifier V n).AcceptsSomeProof 1 := by
  have hno : V.AcceptsAllProofsAtMost 1 := by
    intro ρ hρ
    exact mixed_upper_of_posSemidef _ 1
      (by simpa using QMAPerfectCompleteness.Main.CircuitProof.acceptance_complement_posSemidef V)
      ρ hρ.1 hρ.2
  obtain ⟨⟨ρ,hρ,htrace,haccept⟩,_⟩ := verifier_repetition_semantics V 1 (by norm_num) hyes hno n
  let e := proofTensorEquiv V n
  refine ⟨ρ.submatrix e e, ⟨hρ.submatrix e, ?_⟩, ?_⟩
  · rw [trace_submatrix_equiv, htrace]
  · change 1 ≤ ((Circuit.verifier V n).acceptanceOperator * ρ.submatrix e e).trace.re
    rw [acceptanceOperator_tensorPower, Matrix.submatrix_mul_equiv _ _ e e e,
      trace_submatrix_equiv, haccept]
    norm_num

/-- All witnesses for the actual circuit, including entangled witnesses, have soundness s^n. -/
theorem verifier_soundness (V : Verifier gatesG2) (n : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hno : V.AcceptsAllProofsAtMost s) : (Circuit.verifier V n).AcceptsAllProofsAtMost (s^n) := by
  intro ρ hρ
  let e := proofTensorEquiv V n
  have hp : (ρ.submatrix e.symm e.symm).PosSemidef := hρ.1.submatrix e.symm
  have ht : (ρ.submatrix e.symm e.symm).trace = 1 := by rw [trace_submatrix_equiv, hρ.2]
  have hb := tensorPower_soundness V.acceptanceOperator
    (QMAPerfectCompleteness.Main.CyclicProof.acceptance_posSemidef V) s hs
    (fun σ hp ht => hno σ ⟨hp,ht⟩) n (ρ.submatrix e.symm e.symm) hp ht
  change ((Circuit.verifier V n).acceptanceOperator * ρ).trace.re ≤ s^n
  rw [acceptanceOperator_tensorPower, trace_pairing_submatrix]
  exact hb



end QMAPerfectCompleteness.Main.Repetition.CircuitProof

end

/- Inline helpers retained from Solutions.FixedBlockCopy. -/
section


/-! Explicit fixed-count whole-block duplication, with a direct source-generator continuation. -/
set_option backward.isDefEq.respectTransparency false
open Turing StateTransition
namespace QMAPerfectCompleteness.Uniformity.BlockCopy
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

























































/-- A fixed number of copies of any polynomial-time generator output is polynomial-time. -/
theorem polyTime_output_copy {f : List Bool → List Bool}
    (hf : QAlgorithms.Complexity.PolyTimeComputable f) (n : ℕ) :
    QAlgorithms.Complexity.PolyTimeComputable (fun s => (List.replicate n (f s)).flatten) := by
  obtain ⟨hf⟩ := hf
  exact ⟨computableInPolyTime hf n⟩



end QMAPerfectCompleteness.Uniformity.BlockCopy

end

/- Inline helpers retained from Solutions.RepetitionUniformity. -/
section


/-! Actual TM2 polynomial-time uniformity of fixed positive-count G₂ repetition. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open Turing StateTransition
namespace QMAPerfectCompleteness.Main.Repetition.CompilerTM
open QAlgorithms.Complexity (Str encNat)
open Uniformity









/-- A fixed positive repetition count is uniformly computable by a concrete polynomial-time
TM2 continuation after the original generator, without any generic TM composition axiom. -/
theorem uniformOnVerifierCodes (n : ℕ) (hn : 0<n) :
    ClassTransport.UniformOnVerifierCodes gatesG2 (Encoding.executableCompile n) := by
  intro gen V hgen henc
  have hdup := BlockCopy.polyTime_output_copy hgen n
  obtain ⟨hf⟩ := hdup
  have hc := BinaryComposition.computableContinuation (g := duplicatedCompile n) hf (machine n)
    (Equiv.refl Bool) (Equiv.refl Bool) (timePolynomial n) (fun x => by
      simpa only [Equiv.refl,List.map_id_fun,id_eq,henc x] using outputs_verifier n hn (V x))
  have he : duplicatedCompile n ∘ (fun x => (List.replicate n (gen x)).flatten) =
      (fun x => Encoding.executableCompile n (gen x)) := by
    funext x
    simp only [Function.comp_def,henc x,duplicatedCompile_replicate n hn]
  rw [he] at hc
  exact ⟨hc⟩

theorem uniformOnVerifierCodes_two :
    ClassTransport.UniformOnVerifierCodes gatesG2 (Encoding.executableCompile 2) :=
  uniformOnVerifierCodes 2 (by decide)

theorem uniformOnVerifierCodes_576 :
    ClassTransport.UniformOnVerifierCodes gatesG2 (Encoding.executableCompile 576) :=
  uniformOnVerifierCodes 576 (by decide)

end QMAPerfectCompleteness.Main.Repetition.CompilerTM

end



/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof
namespace QMAPerfectCompleteness.Uniformity.Expansion
end QMAPerfectCompleteness.Uniformity.Expansion



/-! Parametric finite-plan unary gate compiler with four source kinds, three source address
slots, and a captured global wire-count slot. -/
set_option backward.isDefEq.respectTransparency false
open Turing StateTransition
namespace QMAPerfectCompleteness.Uniformity.FinitePlanCompilerQ
open QAlgorithms.Complexity (Str encNat)

inductive Token where
  | bit : Bool → Token
  | addr : Fin 4 → Token
  | count : Token
  deriving DecidableEq, Fintype

structure Config where
  plan : Fin 4 → List Token
  headerOffset : Fin 3 → ℕ
  plan_bound : ∀ kind, (plan kind).length < 2048

open Fin.NatCast in
@[simp high] lemma fin4_natCast_one : (Nat.cast 1 : Fin 4) = 1 := by decide
@[simp high] lemma fin4_ofNat_one : Fin.ofNat 4 1 = 1 := by decide
@[simp high] lemma fin4_ofNat_two : Fin.ofNat 4 2 = 2 := by decide

inductive Label where
  | headerStart : Fin 3 → Label
  | header : Fin 3 → Label
  | discardCount : Label
  | gate : Label
  | tag : Fin 4 → Label
  | read : Fin 4 → Fin 4 → Label
  | emit : Fin 4 → Fin 2048 → Label
  | copy : Fin 4 → Fin 2048 → Fin 4 → Bool → Label
  | clear : Fin 4 → Label
  | finish : Fin 3 → Label
  deriving DecidableEq, Fintype

def addrKey (j : Fin 4) : Fin 10 := ⟨j.val+2,by have := j.isLt; omega⟩
def arity (kind : Fin 4) : ℕ := if kind = 2 then 3 else 1

def nextRead (kind : Fin 4) (j : Fin 4) : Label :=
  if j.val+1 < arity kind then .read kind (Fin.ofNat 4 (j.val+1)) else .emit kind 0

def nextEmit (i : Fin 2048) : Fin 2048 := Fin.ofNat 2048 (i.val+1)

abbrev machine (C : Config) : FinTM2 where
  K := Fin 10
  k₀ := 0
  k₁ := 9
  Γ _ := Bool
  Λ := Label
  main := .headerStart 0
  σ := Option Bool
  initialState := none
  m l := match l with
    | .headerStart j => Statement.pushMany 1 (List.replicate (C.headerOffset j) true) (.goto (fun _ => .header j))
    | .header j => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.push 1 (fun v => v.getD false)
        (.branch (fun v => v.getD false)
          (if j.val < 2 then .push (addrKey 3) (fun _ => true) (.goto (fun _ => .header j))
            else .goto (fun _ => .header j))
          (.goto (fun _ => if j.val < 2 then .headerStart (Fin.ofNat 3 (j.val+1)) else .discardCount)))))
    | .discardCount => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.goto (fun _ => .discardCount)) (.goto (fun _ => .gate))))
    | .gate => .peek 0 (fun _ a => a)
      (.branch Option.isSome (.goto (fun _ => .tag 0)) (.goto (fun _ => .clear 3)))
    | .tag kind => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.goto (fun _ => .tag (Fin.ofNat 4 (kind.val+1))))
        (.goto (fun _ => .read kind 0))))
    | .read kind j => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.push (addrKey j) (fun _ => true) (.goto (fun _ => .read kind j)))
        (.goto (fun _ => nextRead kind j))))
    | .emit kind i => match (C.plan kind)[i.val]? with
      | none => .load (fun _ => none) (.goto (fun _ => .clear 0))
      | some (.bit b) => .load (fun _ => none) (.push 8 (fun _ => b) (.goto (fun _ => .emit kind (nextEmit i))))
      | some .count => .load (fun _ => none) (.push 7 (fun _ => true) (.goto (fun _ => .emit kind (nextEmit i))))
      | some (.addr j) => .load (fun _ => none) (.goto (fun _ => .copy kind i j false))
    | .copy kind i j false => .peek (addrKey j) (fun _ a => a)
      (.branch Option.isSome
        (.pop (addrKey j) (fun v _ => v) (.push 6 (fun _ => true)
          (.push 8 (fun _ => true) (.goto (fun _ => .copy kind i j false)))))
        (.push 8 (fun _ => false) (.goto (fun _ => .copy kind i j true))))
    | .copy kind i j true => .peek 6 (fun _ a => a)
      (.branch Option.isSome
        (.pop 6 (fun v _ => v) (.push (addrKey j) (fun _ => true)
          (.goto (fun _ => .copy kind i j true))))
        (.goto (fun _ => .emit kind (nextEmit i))))
    | .clear j => .peek (addrKey j) (fun _ a => a)
      (.branch Option.isSome
        (.pop (addrKey j) (fun v _ => v) (.goto (fun _ => .clear j)))
        (.goto (fun _ => if j.val < 2 then .clear (Fin.ofNat 4 (j.val+1)) else if j.val = 2 then .gate else .finish 0)))
    | .finish j =>
      let key := if j.val = 0 then (8 : Fin 10) else if j.val = 1 then 7 else 1
      .peek key (fun _ a => a)
        (.branch Option.isSome
          (.pop key (fun v _ => v) (.push 9 (fun v => v.getD false) (.goto (fun _ => .finish j))))
          (if j.val = 0 then .push 9 (fun _ => false) (.goto (fun _ => .finish 1))
            else if j.val = 1 then .goto (fun _ => .finish 2)
            else .load (fun _ => none) .halt))

structure Data where
  input : Str := []
  header : Str := []
  wires : Fin 4 → Str := fun _ => []
  tmp : Str := []
  count : Str := []
  body : Str := []
  output : Str := []

def Data.stacks (d : Data) : Fin 10 → Str :=
  ![d.input,d.header,d.wires 0,d.wires 1,d.wires 2,d.wires 3,d.tmp,d.count,d.body,d.output]

variable (C : Config)

def cfg (C : Config) (l : Label) (v : Option Bool) (d : Data) : (machine C).Cfg := ⟨some l,v,d.stacks⟩



lemma read_true_step (kind : Fin 4) (j : Fin 4) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.read kind j) v {d with input := true::s}) =
      some (cfg C (.read kind j) (some true)
        {d with input := s,wires := Function.update d.wires j (true::d.wires j)}) := by
  fin_cases j <;> simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,addrKey,TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma read_false_step (kind : Fin 4) (j : Fin 4) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.read kind j) v {d with input := false::s}) =
      some (cfg C (nextRead kind j) (some false) {d with input := s}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,addrKey,TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma read_run (kind : Fin 4) (j : Fin 4) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      (some (cfg C (.read kind j) v {d with input := encNat w++tail})) =
      some (cfg C (nextRead kind j) (some false)
        {d with input := tail,wires := Function.update d.wires j (List.replicate w true++d.wires j)}) := by
  induction w generalizing v d with
  | zero =>
    simpa [encNat] using read_false_step C kind j v d tail
  | succ w ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      ((machine C).step (cfg C (.read kind j) v {d with input := true::(encNat w++tail)})) = _
    rw [read_true_step C]
    have hrep : List.replicate w true ++ true::d.wires j =
        List.replicate (w+1) true ++ d.wires j := by
      rw [List.replicate_add]
      simp
    simpa only [Function.update_self,Function.update_idem,hrep] using
      ih (some true) {d with wires := Function.update d.wires j (true::d.wires j)}


lemma copy_scan_true_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (s : Str) :
    (machine C).step (cfg C (.copy kind i j false) v
      {d with wires := Function.update d.wires j (true::s)}) =
      some (cfg C (.copy kind i j false) (some true)
        {d with wires := Function.update d.wires j s,tmp := true::d.tmp,body := true::d.body}) := by
  fin_cases j <;> simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,addrKey,TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_scan_nil_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.copy kind i j false) v {d with wires := Function.update d.wires j []}) =
      some (cfg C (.copy kind i j true) none
        {d with wires := Function.update d.wires j [],body := false::d.body}) := by
  fin_cases j <;> simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,addrKey,TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_restore_true_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (s : Str) :
    (machine C).step (cfg C (.copy kind i j true) v {d with tmp := true::s}) =
      some (cfg C (.copy kind i j true) (some true)
        {d with tmp := s,wires := Function.update d.wires j (true::d.wires j)}) := by
  fin_cases j <;> simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,addrKey,TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_restore_nil_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.copy kind i j true) v {d with tmp := []}) =
      some (cfg C (.emit kind (nextEmit i)) none {d with tmp := []}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,addrKey,TM2.stepAux]

lemma copy_scan_run (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (w : ℕ) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      (some (cfg C (.copy kind i j false) v {d with wires := Function.update d.wires j (List.replicate w true)})) =
      some (cfg C (.copy kind i j true) none
        {d with wires := Function.update d.wires j [],tmp := List.replicate w true++d.tmp,body := false::(List.replicate w true++d.body)}) := by
  induction w generalizing v d with
  | zero => simpa using copy_scan_nil_step C kind i j v d
  | succ w ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      ((machine C).step (cfg C (.copy kind i j false) v
        {d with wires := Function.update d.wires j (true::List.replicate w true)})) = _
    rw [copy_scan_true_step C]
    have ht : List.replicate w true ++ true::d.tmp = List.replicate (w+1) true++d.tmp := by
      rw [List.replicate_add]; simp
    have hb : List.replicate w true ++ true::d.body = List.replicate (w+1) true++d.body := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_idem,ht,hb] using ih (some true)
      {d with tmp := true::d.tmp,body := true::d.body}

lemma copy_restore_run (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (w : ℕ) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      (some (cfg C (.copy kind i j true) v {d with tmp := List.replicate w true})) =
      some (cfg C (.emit kind (nextEmit i)) none
        {d with tmp := [],wires := Function.update d.wires j (List.replicate w true++d.wires j)}) := by
  induction w generalizing v d with
  | zero => simpa using copy_restore_nil_step C kind i j v d
  | succ w ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      ((machine C).step (cfg C (.copy kind i j true) v {d with tmp := true::List.replicate w true})) = _
    rw [copy_restore_true_step C]
    have hr : List.replicate w true ++ true::d.wires j = List.replicate (w+1) true++d.wires j := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_self,Function.update_idem,hr] using ih (some true)
      {d with wires := Function.update d.wires j (true::d.wires j)}

/-- Copy one unary wire address to the reverse output buffer while restoring its source stack. -/
lemma copy_address_run (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (w : ℕ) (hw : d.wires j = List.replicate w true) (htmp : d.tmp = []) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[2*w+2]
      (some (cfg C (.copy kind i j false) v d)) =
      some (cfg C (.emit kind (nextEmit i)) none {d with body := (encNat w).reverse++d.body}) := by
  have hd : {d with wires := Function.update d.wires j (List.replicate w true)} = d := by
    rw [← hw,Function.update_eq_self]
  have hs := copy_scan_run C kind i j v d w
  rw [hd] at hs
  rw [show 2*w+2 = (w+1)+(w+1) by omega,Function.iterate_add_apply,hs]
  simp only [htmp,List.append_nil]
  have hr := copy_restore_run C kind i j none
    {d with wires := Function.update d.wires j [],body := false::(List.replicate w true++d.body)} w
  have hu : Function.update d.wires j (List.replicate w true) = d.wires := by
    rw [← hw,Function.update_eq_self]
  simpa only [Function.update_self,Function.update_idem,List.nil_append,List.append_nil,hu,
    encNat,List.reverse_append,List.reverse_singleton,List.reverse_replicate,
    List.singleton_append,List.cons_append,htmp] using hr



def nextClear (j : Fin 4) : Label :=
  if j.val < 2 then .clear (Fin.ofNat 4 (j.val+1)) else if j.val = 2 then .gate else .finish 0

lemma discard_true_step (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C .discardCount v {d with input := true::s}) =
      some (cfg C .discardCount (some true) {d with input := s}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma discard_false_step (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C .discardCount v {d with input := false::s}) =
      some (cfg C .gate (some false) {d with input := s}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma discard_run (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      (some (cfg C .discardCount v {d with input := encNat w++tail})) =
      some (cfg C .gate (some false) {d with input := tail}) := by
  induction w generalizing v d with
  | zero => simpa [encNat] using discard_false_step C v d tail
  | succ w ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      ((machine C).step (cfg C .discardCount v {d with input := true::(encNat w++tail)})) = _
    rw [discard_true_step C]
    exact ih (some true) d

lemma clear_true_step (j : Fin 4) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.clear j) v {d with wires := Function.update d.wires j (true::s)}) =
      some (cfg C (.clear j) (some true) {d with wires := Function.update d.wires j s}) := by
  fin_cases j <;> simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux,addrKey]
  all_goals
    funext k
    fin_cases k <;> simp

lemma clear_nil_step (j : Fin 4) (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.clear j) v {d with wires := Function.update d.wires j []}) =
      some (cfg C (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  fin_cases j <;> simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux,addrKey,nextClear]

lemma clear_run (j : Fin 4) (v : Option Bool) (d : Data) (w : ℕ) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      (some (cfg C (.clear j) v {d with wires := Function.update d.wires j (List.replicate w true)})) =
      some (cfg C (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  induction w generalizing v d with
  | zero => simpa using clear_nil_step C j v d
  | succ w ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      ((machine C).step (cfg C (.clear j) v {d with wires := Function.update d.wires j (true::List.replicate w true)})) = _
    rw [clear_true_step C]
    exact ih (some true) d


def tokenBits (a : Fin 4 → ℕ) : Token → Str
  | .bit b => [b]
  | .addr j => encNat (a j)
  | .count => []

def tokenCount : Token → ℕ
  | .count => 1
  | _ => 0

def tokenCost (a : Fin 4 → ℕ) : Token → ℕ
  | .addr j => 2*a j+3
  | _ => 1

def execToken (a : Fin 4 → ℕ) (t : Token) (d : Data) : Data :=
  {d with body := (tokenBits a t).reverse++d.body,count := List.replicate (tokenCount t) true++d.count}

def execTokens (a : Fin 4 → ℕ) : List Token → Data → Data
  | [],d => d
  | t::ts,d => execTokens a ts (execToken a t d)




lemma emit_bit_step (kind : Fin 4) (i : Fin 2048) (b : Bool) (h : (C.plan kind)[i.val]? = some (.bit b))
    (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.emit kind i) v d) =
      some (cfg C (.emit kind (nextEmit i)) none {d with body := b::d.body}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux,h]
  funext k
  fin_cases k <;> simp

lemma emit_count_step (kind : Fin 4) (i : Fin 2048) (h : (C.plan kind)[i.val]? = some .count)
    (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.emit kind i) v d) =
      some (cfg C (.emit kind (nextEmit i)) none {d with count := true::d.count}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux,h]
  funext k
  fin_cases k <;> simp

lemma emit_addr_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (h : (C.plan kind)[i.val]? = some (.addr j))
    (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.emit kind i) v d) = some (cfg C (.copy kind i j false) none d) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux,h]

lemma emit_none_step (kind : Fin 4) (i : Fin 2048) (h : (C.plan kind)[i.val]? = none)
    (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.emit kind i) v d) = some (cfg C (.clear 0) none d) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux,h]

lemma emit_token_run (kind : Fin 4) (i : Fin 2048) (t : Token) (h : (C.plan kind)[i.val]? = some t)
    (v : Option Bool) (d : Data) (a : Fin 4 → ℕ)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[tokenCost a t]
      (some (cfg C (.emit kind i) v d)) =
      some (cfg C (.emit kind (nextEmit i)) none (execToken a t d)) := by
  cases t with
  | bit b =>
    change (machine C).step (cfg C (.emit kind i) v d) = _
    simpa only [execToken,tokenBits,tokenCount,List.reverse_singleton,List.singleton_append,
      List.replicate_zero,List.nil_append] using emit_bit_step C kind i b h v d
  | count =>
    change (machine C).step (cfg C (.emit kind i) v d) = _
    simpa only [execToken,tokenBits,tokenCount,List.reverse_nil,List.nil_append,
      List.replicate_one,List.singleton_append] using emit_count_step C kind i h v d
  | addr j =>
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[2*a j+3] _ = _
    rw [show 2*a j+3 = (2*a j+2)+1 by omega,Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[2*a j+2]
      ((machine C).step (cfg C (.emit kind i) v d)) = _
    rw [emit_addr_step C kind i j h,copy_address_run C kind i j none d (a j) (hw j) htmp]
    rfl


lemma emit_suffix_run (kind : Fin 4) (ts : List Token) :
    ∀ (pre : List Token) (hp : C.plan kind = pre++ts) (i : Fin 2048) (hi : i.val = pre.length)
      (v : Option Bool) (d : Data) (a : Fin 4 → ℕ)
      (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []),
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[(ts.map (tokenCost a)).sum+1]
      (some (cfg C (.emit kind i) v d)) =
      some (cfg C (.clear 0) none (execTokens a ts d)) := by
  induction ts with
  | nil =>
    intro pre hp i hi v d a hw htmp
    change (machine C).step (cfg C (.emit kind i) v d) = _
    apply emit_none_step C
    rw [hi,show C.plan kind = pre by simpa using hp]
    simp
  | cons t ts ih =>
    intro pre hp i hi v d a hw htmp
    have hget : (C.plan kind)[i.val]? = some t := by
      rw [hi,hp,List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hn : (nextEmit i).val = (pre++[t]).length := by
      have hb := C.plan_bound kind
      rw [hp,List.length_append,List.length_cons] at hb
      simp only [nextEmit,Fin.val_ofNat,List.length_append,List.length_singleton]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [List.map_cons,List.sum_cons]
    rw [show tokenCost a t+(ts.map (tokenCost a)).sum+1 =
        ((ts.map (tokenCost a)).sum+1)+tokenCost a t by omega,
      Function.iterate_add_apply,emit_token_run C kind i t hget v d a hw htmp]
    exact ih (pre++[t]) (by simpa only [List.append_assoc,List.singleton_append] using hp)
      (nextEmit i) hn none (execToken a t d) a hw htmp

lemma emit_plan_run (kind : Fin 4) (v : Option Bool) (d : Data) (a : Fin 4 → ℕ)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[((C.plan kind).map (tokenCost a)).sum+1]
      (some (cfg C (.emit kind 0) v d)) =
      some (cfg C (.clear 0) none (execTokens a (C.plan kind) d)) :=
  emit_suffix_run C kind (C.plan kind) [] rfl 0 rfl v d a hw htmp

lemma execTokens_effect (a : Fin 4 → ℕ) (ts : List Token) (d : Data) :
    execTokens a ts d =
      {d with body := (ts.flatMap (tokenBits a)).reverse++d.body,count :=         List.replicate ((ts.map tokenCount).sum) true++d.count} := by
  induction ts generalizing d with
  | nil => simp [execTokens]
  | cons t ts ih =>
    rw [execTokens,ih]
    simp only [execToken,List.flatMap_cons,List.reverse_append,List.append_assoc,
      List.map_cons,List.sum_cons]
    have hc : List.replicate ((ts.map tokenCount).sum) true ++
        (List.replicate (tokenCount t) true++d.count) =
        List.replicate (tokenCount t+(ts.map tokenCount).sum) true++d.count := by
      rw [← List.append_assoc,← List.replicate_add,Nat.add_comm]
    rw [hc]


lemma clear_actual_run (j : Fin 4) (v : Option Bool) (d : Data) (w : ℕ)
    (hw : d.wires j = List.replicate w true) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w+1]
      (some (cfg C (.clear j) v d)) =
      some (cfg C (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  have hd : {d with wires := Function.update d.wires j (List.replicate w true)} = d := by
    rw [← hw,Function.update_eq_self]
  have h := clear_run C j v d w
  rwa [hd] at h

lemma finish_body_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    (machine C).step (cfg C (.finish 0) v {d with body := b::s}) =
      some (cfg C (.finish 0) (some b) {d with body := s,output := b::d.output}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_body_nil (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.finish 0) v {d with body := []}) =
      some (cfg C (.finish 1) none {d with body := [],output := false::d.output}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_count_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    (machine C).step (cfg C (.finish 1) v {d with count := b::s}) =
      some (cfg C (.finish 1) (some b) {d with count := s,output := b::d.output}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_count_nil (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.finish 1) v {d with count := []}) =
      some (cfg C (.finish 2) none {d with count := []}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]

lemma finish_header_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    (machine C).step (cfg C (.finish 2) v {d with header := b::s}) =
      some (cfg C (.finish 2) (some b) {d with header := s,output := b::d.output}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_header_nil (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.finish 2) v {d with header := []}) =
      some (⟨none,none,({d with header := []} : Data).stacks⟩ : (machine C).Cfg) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]

lemma finish_body_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length+1]
      (some (cfg C (.finish 0) v {d with body := s})) =
      some (cfg C (.finish 1) none {d with body := [],output := false::(s.reverse++d.output)}) := by
  induction s generalizing v d with
  | nil => simpa using finish_body_nil C v d
  | cons b s ih =>
    rw [List.length_cons,Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length+1]
      ((machine C).step (cfg C (.finish 0) v {d with body := b::s})) = _
    rw [finish_body_cons C]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (some b) {d with output := b::d.output}

lemma finish_count_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length+1]
      (some (cfg C (.finish 1) v {d with count := s})) =
      some (cfg C (.finish 2) none {d with count := [],output := s.reverse++d.output}) := by
  induction s generalizing v d with
  | nil => simpa using finish_count_nil C v d
  | cons b s ih =>
    rw [List.length_cons,Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length+1]
      ((machine C).step (cfg C (.finish 1) v {d with count := b::s})) = _
    rw [finish_count_cons C]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (some b) {d with output := b::d.output}

lemma finish_header_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length+1]
      (some (cfg C (.finish 2) v {d with header := s})) =
      some (⟨none,none,({d with header := [],output := s.reverse++d.output} : Data).stacks⟩ : (machine C).Cfg) := by
  induction s generalizing v d with
  | nil => simpa using finish_header_nil C v d
  | cons b s ih =>
    rw [List.length_cons,Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length+1]
      ((machine C).step (cfg C (.finish 2) v {d with header := b::s})) = _
    rw [finish_header_cons C]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (some b) {d with output := b::d.output}





def nextHeader (j : Fin 3) : Label :=
  if j.val < 2 then .headerStart (Fin.ofNat 3 (j.val+1)) else .discardCount

def capture (j : Fin 3) (w : ℕ) (u : Fin 4 → Str) : Fin 4 → Str :=
  if j.val < 2 then Function.update u 3 (List.replicate w true++u 3) else u

@[simp] lemma capture_zero (j : Fin 3) (u : Fin 4 → Str) : capture j 0 u = u := by
  simp [capture]

lemma replicate_cons (w : ℕ) (s : Str) :
    List.replicate w true++true::s = List.replicate (w+1) true++s := by
  rw [List.replicate_add]
  simp

lemma capture_succ (j : Fin 3) (w : ℕ) (u : Fin 4 → Str) :
    capture j w (capture j 1 u) = capture j (w+1) u := by
  by_cases hj : j.val < 2
  · simp [capture,hj,Function.update_idem,replicate_cons]
  · simp [capture,hj]

lemma header_start_step (j : Fin 3) (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.headerStart j) v d) =
      some (cfg C (.header j) v {d with header := List.replicate (C.headerOffset j) true++d.header}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux,Statement.stepAux_pushMany]
  funext k
  fin_cases k <;> simp

lemma header_true_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.header j) v {d with input := true::s}) =
      some (cfg C (.header j) (some true)
        {d with input := s,header := true::d.header,wires := capture j 1 d.wires}) := by
  fin_cases j <;> simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux,capture,addrKey]
  all_goals
    funext k
    fin_cases k <;> simp

lemma header_false_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.header j) v {d with input := false::s}) =
      some (cfg C (nextHeader j) (some false) {d with input := s,header := false::d.header}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux,nextHeader]
  funext k
  fin_cases k <;> simp

lemma header_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w+1]
      (some (cfg C (.header j) v {d with input := encNat w++tail})) =
      some (cfg C (nextHeader j) (some false)
        {d with input := tail,header := (encNat w).reverse++d.header,wires := capture j w d.wires}) := by
  induction w generalizing v d with
  | zero =>
    change (machine C).step (cfg C (.header j) v {d with input := encNat 0++tail}) = _
    simpa only [encNat,List.replicate_zero,List.nil_append,List.reverse_singleton,
      List.singleton_append,capture_zero] using header_false_step C j v d tail
  | succ w ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply]
    change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w+1]
      ((machine C).step (cfg C (.header j) v {d with input := true::(encNat w++tail)})) = _
    rw [header_true_step C]
    have hr : (encNat w).reverse++true::d.header = (encNat (w+1)).reverse++d.header := by
      simpa only [encNat,List.reverse_append,List.reverse_singleton,List.reverse_replicate,
        List.singleton_append,List.cons_append,List.nil_append] using congrArg (List.cons false) (replicate_cons w d.header)
    simpa only [hr,capture_succ] using ih (some true)
      {d with header := true::d.header,wires := capture j 1 d.wires}

lemma header_offset_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w+2]
      (some (cfg C (.headerStart j) v {d with input := encNat w++tail})) =
      some (cfg C (nextHeader j) (some false)
        {d with input := tail,header := (encNat (w+C.headerOffset j)).reverse++d.header,wires := capture j w d.wires}) := by
  rw [show w+2 = (w+1)+1 by omega,Function.iterate_succ_apply]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w+1]
    ((machine C).step (cfg C (.headerStart j) v {d with input := encNat w++tail})) = _
  rw [header_start_step C]
  have h := header_run C j v {d with header := List.replicate (C.headerOffset j) true++d.header} w tail
  simpa only [encNat,List.reverse_append,List.reverse_singleton,List.reverse_replicate,
    List.singleton_append,List.cons_append,List.nil_append,← List.append_assoc,← List.replicate_add] using h




lemma gate_nil_step (v : Option Bool) (d : Data) :
    (machine C).step (cfg C .gate v {d with input := []}) =
      some (cfg C (.clear 3) none {d with input := []}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]

lemma gate_start_step (v : Option Bool) (d : Data) (xs : Str) (hxs : xs ≠ []) :
    (machine C).step (cfg C .gate v {d with input := xs}) =
      some (cfg C (.tag 0) xs.head? {d with input := xs}) := by
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons b xs => simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]

lemma tag_true_step (kind : Fin 4) (v : Option Bool) (d : Data) (tail : Str) :
    (machine C).step (cfg C (.tag kind) v {d with input := true::tail}) =
      some (cfg C (.tag (Fin.ofNat 4 (kind.val+1))) (some true) {d with input := tail}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma tag_false_step (kind : Fin 4) (v : Option Bool) (d : Data) (tail : Str) :
    (machine C).step (cfg C (.tag kind) v {d with input := false::tail}) =
      some (cfg C (.read kind 0) (some false) {d with input := tail}) := by
  simp [FinTM2.step,TM2.step,machine,cfg,Data.stacks,TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma tag_unary_run (w : ℕ) : ∀ (kind : Fin 4) (hk : kind.val+w < 4)
    (v : Option Bool) (d : Data) (tail : Str),
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w+1]
      (some (cfg C (.tag kind) v {d with input := encNat w++tail})) =
      some (cfg C (.read ⟨kind.val+w,hk⟩ 0) (some false) {d with input := tail}) := by
  induction w with
  | zero =>
    intro kind hk v d tail
    change (machine C).step (cfg C (.tag kind) v {d with input := false::tail}) = _
    simpa only [Nat.add_zero] using tag_false_step C kind v d tail
  | succ w ih =>
    intro kind hk v d tail
    rw [Nat.succ_add,Function.iterate_succ_apply]
    change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w+1]
      ((machine C).step (cfg C (.tag kind) v {d with input := true::(encNat w++tail)})) = _
    rw [tag_true_step C]
    have hn : (Fin.ofNat 4 (kind.val+1)).val = kind.val+1 := by
      rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]
    have h := ih (Fin.ofNat 4 (kind.val+1)) (by rw [hn]; omega) (some true) d tail
    have heq : (⟨kind.val+(w+1),hk⟩ : Fin 4) =
        ⟨(Fin.ofNat 4 (kind.val+1)).val+w,by rw [hn]; omega⟩ := by
      apply Fin.ext
      simp only [hn]
      omega
    simpa only [heq] using h

lemma tag_dispatch_run (kind : Fin 4) (v : Option Bool) (d : Data) (tail : Str) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[kind.val+2]
      (some (cfg C .gate v {d with input := encNat kind.val++tail})) =
      some (cfg C (.read kind 0) (some false) {d with input := tail}) := by
  rw [show kind.val+2 = (kind.val+1)+1 by omega,Function.iterate_succ_apply]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[kind.val+1]
    ((machine C).step (cfg C .gate v {d with input := encNat kind.val++tail})) = _
  rw [gate_start_step C v d _ (by
    intro h
    have := congrArg List.length h
    simp [encNat] at this)]
  simpa only [Fin.val_zero,Nat.zero_add] using tag_unary_run C kind.val 0 (by simpa using kind.isLt)
    (encNat kind.val++tail).head? d tail


def baseWires (N : ℕ) : Fin 4 → Str := fun j => if j = 3 then List.replicate N true else []

def rawInstr (kind : Fin 4) (a : Fin 4 → ℕ) : Main.RawEncoding.Instruction :=
  ⟨kind.val,if kind = 2 then [a 0,a 1,a 2] else [a 0]⟩

def sourceWires (kind : Fin 4) (a : Fin 4 → ℕ) : Str :=
  (rawInstr kind a).wires.flatMap encNat

def Valid (kind : Fin 4) (a : Fin 4 → ℕ) : Prop :=
  if kind = 2 then True else a 1 = 0 ∧ a 2 = 0

def readTime (kind : Fin 4) (a : Fin 4 → ℕ) : ℕ :=
  if kind = 2 then a 0+a 1+a 2+3 else a 0+1

def parseTime (kind : Fin 4) (a : Fin 4 → ℕ) : ℕ := readTime kind a+(kind.val+2)

lemma read_one_run (kind : Fin 4) (hk : arity kind = 1) (v : Option Bool)
    (d : Data) (a : Fin 4 → ℕ) (tail : Str) (hc : d.wires = baseWires (a 3))
    (h1 : a 1 = 0) (h2 : a 2 = 0) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 0+1]
      (some (cfg C (.read kind 0) v {d with input := encNat (a 0)++tail})) =
      some (cfg C (.emit kind 0) (some false)
        {d with input := tail,wires := fun j => List.replicate (a j) true}) := by
  rw [read_run C kind 0 v d (a 0) tail]
  simp only [nextRead,hk,Fin.val_zero,Nat.zero_add,lt_self_iff_false,ite_false]
  congr 1
  congr 2
  funext j
  fin_cases j <;> simp [hc,baseWires,h1,h2]

lemma read_two_run (kind : Fin 4) (hk : arity kind = 2) (v : Option Bool)
    (d : Data) (a : Fin 4 → ℕ) (tail : Str) (hc : d.wires = baseWires (a 3))
    (h2 : a 2 = 0) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 0+a 1+2]
      (some (cfg C (.read kind 0) v {d with input := encNat (a 0)++(encNat (a 1)++tail)})) =
      some (cfg C (.emit kind 0) (some false)
        {d with input := tail,wires := fun j => List.replicate (a j) true}) := by
  rw [show a 0+a 1+2 = (a 1+1)+(a 0+1) by omega,Function.iterate_add_apply,
    read_run C kind 0 v d (a 0) (encNat (a 1)++tail)]
  have hn : nextRead kind 0 = .read kind 1 := by simp [nextRead,hk]
  rw [hn,read_run C kind 1 (some false)
    {d with wires := Function.update d.wires 0 (List.replicate (a 0) true++d.wires 0)} (a 1) tail]
  simp only [nextRead,hk,Fin.val_one,lt_self_iff_false,ite_false]
  congr 1
  congr 2
  funext j
  fin_cases j <;> simp [hc,baseWires,h2]

lemma read_three_run (kind : Fin 4) (hk : arity kind = 3) (v : Option Bool)
    (d : Data) (a : Fin 4 → ℕ) (tail : Str) (hc : d.wires = baseWires (a 3)) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 0+a 1+a 2+3]
      (some (cfg C (.read kind 0) v {d with input := encNat (a 0)++(encNat (a 1)++(encNat (a 2)++tail))})) =
      some (cfg C (.emit kind 0) (some false)
        {d with input := tail,wires := fun j => List.replicate (a j) true}) := by
  rw [show a 0+a 1+a 2+3 = (a 2+1)+((a 1+1)+(a 0+1)) by omega,
    Function.iterate_add_apply _ (a 2+1) ((a 1+1)+(a 0+1)),Function.iterate_add_apply _ (a 1+1) (a 0+1),
    read_run C kind 0 v d (a 0) _]
  have hn0 : nextRead kind 0 = .read kind 1 := by simp [nextRead,hk]
  have hn1 : nextRead kind 1 = .read kind 2 := by simp [nextRead,hk]
  rw [hn0,read_run C kind 1 (some false)
    {d with wires := Function.update d.wires 0 (List.replicate (a 0) true++d.wires 0)} (a 1) _]
  rw [hn1,read_run C kind 2 (some false)
    {d with wires := Function.update (Function.update d.wires 0 (List.replicate (a 0) true++d.wires 0)) 1       (List.replicate (a 1) true++(Function.update d.wires 0 (List.replicate (a 0) true++d.wires 0)) 1)} (a 2) tail]
  have hn2 : nextRead kind 2 = .emit kind 0 := by simp [nextRead,hk]
  rw [hn2]
  congr 1
  congr 2
  funext j
  fin_cases j <;> simp [hc,baseWires]

lemma parse_gate_run (kind : Fin 4) (v : Option Bool) (d : Data) (a : Fin 4 → ℕ) (tail : Str)
    (hc : d.wires = baseWires (a 3)) (hz : Valid kind a) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[parseTime kind a]
      (some (cfg C .gate v {d with input := (rawInstr kind a).encode++tail})) =
      some (cfg C (.emit kind 0) (some false)
        {d with input := tail,wires := fun j => List.replicate (a j) true}) := by
  rw [parseTime,Function.iterate_add_apply]
  have he : (rawInstr kind a).encode++tail = encNat kind.val++(sourceWires kind a++tail) := by
    simp [Main.RawEncoding.Instruction.encode,sourceWires,rawInstr,List.append_assoc]
  rw [he,tag_dispatch_run C kind v d (sourceWires kind a++tail)]
  fin_cases kind
  · simpa [sourceWires,rawInstr,readTime,List.append_assoc] using read_one_run C 0 rfl (some false) d a tail hc hz.1 hz.2
  · simpa [sourceWires,rawInstr,readTime,List.append_assoc] using read_one_run C 1 rfl (some false) d a tail hc hz.1 hz.2
  · simpa [sourceWires,rawInstr,readTime,List.append_assoc] using read_three_run C 2 rfl (some false) d a tail hc
  · simpa [sourceWires,rawInstr,readTime,List.append_assoc] using read_one_run C 3 rfl (some false) d a tail hc hz.1 hz.2


def bodyCode (kind : Fin 4) (a : Fin 4 → ℕ) : Str := (C.plan kind).flatMap (tokenBits a)
def gateCount (kind : Fin 4) : ℕ := ((C.plan kind).map tokenCount).sum
def gateTime (kind : Fin 4) (a : Fin 4 → ℕ) : ℕ :=
  parseTime kind a+(((C.plan kind).map (tokenCost a)).sum+1)+(a 0+a 1+a 2+3)

lemma exec_plan_effect (kind : Fin 4) (a : Fin 4 → ℕ) (d : Data) :
    execTokens a (C.plan kind) d =
      {d with body := (bodyCode C kind a).reverse++d.body,count := List.replicate (gateCount C kind) true++d.count} := by
  rw [execTokens_effect]
  rfl

lemma clear_sources_run (a : Fin 4 → ℕ) (v : Option Bool) (d : Data)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 0+a 1+a 2+3]
      (some (cfg C (.clear 0) v d)) =
      some (cfg C .gate none {d with wires := baseWires (a 3)}) := by
  rw [show a 0+a 1+a 2+3 = (a 2+1)+((a 1+1)+(a 0+1)) by omega,
    Function.iterate_add_apply _ (a 2+1) ((a 1+1)+(a 0+1)),
    Function.iterate_add_apply _ (a 1+1) (a 0+1),clear_actual_run C 0 v d (a 0) (hw 0)]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 2+1]
    ((fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 1+1]
      (some (cfg C (.clear 1) none {d with wires := Function.update d.wires 0 []}))) = _
  rw [clear_actual_run C 1 none _ (a 1) (by simpa using hw 1)]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 2+1]
    (some (cfg C (.clear 2) none {d with wires := Function.update (Function.update d.wires 0 []) 1 []})) = _
  rw [clear_actual_run C 2 none _ (a 2) (by simpa using hw 2)]
  congr 1
  congr 2
  funext j
  fin_cases j <;> simp [baseWires,hw]

lemma gate_run (kind : Fin 4) (v : Option Bool) (d : Data) (a : Fin 4 → ℕ) (tail : Str)
    (hc : d.wires = baseWires (a 3)) (htmp : d.tmp = []) (hz : Valid kind a) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[gateTime C kind a]
      (some (cfg C .gate v {d with input := (rawInstr kind a).encode++tail})) =
      some (cfg C .gate none {d with input := tail,body := (bodyCode C kind a).reverse++d.body,count := List.replicate (gateCount C kind) true++d.count}) := by
  rw [gateTime,show parseTime kind a+(((C.plan kind).map (tokenCost a)).sum+1)+(a 0+a 1+a 2+3) =
      (a 0+a 1+a 2+3)+((((C.plan kind).map (tokenCost a)).sum+1)+parseTime kind a) by omega,
    Function.iterate_add_apply _ (a 0+a 1+a 2+3) _,
    Function.iterate_add_apply _ (((C.plan kind).map (tokenCost a)).sum+1) _,
    parse_gate_run C kind v d a tail hc hz]
  rw [emit_plan_run C kind (some false) {d with input := tail,wires := fun j => List.replicate (a j) true}
    a (fun _ => rfl) htmp,exec_plan_effect C]
  simpa only [hc] using clear_sources_run C a none
    {d with input := tail,wires := fun j => List.replicate (a j) true,body := (bodyCode C kind a).reverse++d.body,count := List.replicate (gateCount C kind) true++d.count}
    (fun _ => rfl)

abbrev Recipe := Fin 4 × (Fin 4 → ℕ)
def Recipe.Valid (r : Recipe) : Prop := QMAPerfectCompleteness.Uniformity.FinitePlanCompilerQ.Valid r.1 r.2

def sourceBody (rs : List Recipe) : Str := rs.flatMap (fun r => (rawInstr r.1 r.2).encode)
def targetBody (rs : List Recipe) : Str := rs.flatMap (fun r => bodyCode C r.1 r.2)
def targetCount (rs : List Recipe) : ℕ := (rs.map (fun r => gateCount C r.1)).sum
def bodyTime (rs : List Recipe) : ℕ := (rs.map (fun r => gateTime C r.1 r.2)).sum

lemma body_run (N : ℕ) (rs : List Recipe) : ∀ (v : Option Bool) (d : Data) (tail : Str)
    (hc : d.wires = baseWires N) (htmp : d.tmp = []) (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = N),
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[bodyTime C rs]
      (some (cfg C .gate v {d with input := sourceBody rs++tail})) =
      some (cfg C .gate (if rs = [] then v else none)
        {d with input := tail,body := (targetBody C rs).reverse++d.body,count := List.replicate (targetCount C rs) true++d.count}) := by
  induction rs with
  | nil => intro v d tail hc htmp hv; simp [bodyTime,sourceBody,targetBody,targetCount]
  | cons r rs ih =>
    intro v d tail hc htmp hv
    simp only [bodyTime,List.map_cons,List.sum_cons,sourceBody,List.flatMap_cons,List.append_assoc]
    rw [Nat.add_comm (gateTime C r.1 r.2),Function.iterate_add_apply]
    have hg := gate_run C r.1 v d r.2 (sourceBody rs++tail)
      (by rw [(hv r (by simp)).2]; exact hc) htmp (hv r (by simp)).1
    simp only [sourceBody] at hg
    rw [hg]
    have htail := ih none
      {d with body := (bodyCode C r.1 r.2).reverse++d.body,count := List.replicate (gateCount C r.1) true++d.count}
      tail hc htmp (fun q hq => hv q (by simp [hq]))
    simp only [bodyTime,sourceBody] at htail
    rw [htail]
    simp only [targetBody,List.flatMap_cons,List.reverse_append,List.append_assoc,
      targetCount,List.map_cons,List.sum_cons,List.cons_ne_nil,if_false,ite_self]
    have hcnt : List.replicate ((rs.map (fun q => gateCount C q.1)).sum) true++
        (List.replicate (gateCount C r.1) true++d.count) =
        List.replicate (gateCount C r.1+(rs.map (fun q => gateCount C q.1)).sum) true++d.count := by
      rw [← List.append_assoc,← List.replicate_add,Nat.add_comm]
    rw [hcnt]

lemma rawInstr_args_le (kind : Fin 4) (a : Fin 4 → ℕ) (hz : Valid kind a) :
    a 0+a 1+a 2 ≤ (rawInstr kind a).encode.length := by
  fin_cases kind <;> simp [Valid] at hz <;>
    simp [rawInstr,Main.RawEncoding.Instruction.encode,Main.Encoding.encNat_length] <;> omega

lemma parseTime_length (kind : Fin 4) (a : Fin 4 → ℕ) :
    parseTime kind a = (rawInstr kind a).encode.length+1 := by
  fin_cases kind <;> simp [parseTime,readTime,rawInstr,Main.RawEncoding.Instruction.encode,Main.Encoding.encNat_length] <;> omega

lemma arg_le (a : Fin 4 → ℕ) (j : Fin 4) : a j ≤ a 0+a 1+a 2+a 3 := by
  fin_cases j
  · change a 0 ≤ a 0+a 1+a 2+a 3; omega
  · change a 1 ≤ a 0+a 1+a 2+a 3; omega
  · change a 2 ≤ a 0+a 1+a 2+a 3; omega
  · change a 3 ≤ a 0+a 1+a 2+a 3; omega

lemma tokenCost_bound (a : Fin 4 → ℕ) (t : Token) :
    tokenCost a t ≤ 2*(a 0+a 1+a 2+a 3)+3 := by
  cases t with
  | addr j => have h := arg_le a j; simp only [tokenCost]; omega
  | bit b => simp only [tokenCost]; omega
  | count => simp only [tokenCost]; omega

lemma sum_map_le (ts : List Token) (f : Token → ℕ) (B : ℕ) (hf : ∀ t ∈ ts, f t ≤ B) :
    (ts.map f).sum ≤ ts.length*B := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht := hf t (by simp)
    have hi := ih (fun q hq => hf q (by simp [hq]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

lemma plan_cost_bound (kind : Fin 4) (a : Fin 4 → ℕ) :
    ((C.plan kind).map (tokenCost a)).sum ≤ 2048*(2*(a 0+a 1+a 2+a 3)+3) := by
  exact (sum_map_le (C.plan kind) _ _ (fun t _ => tokenCost_bound a t)).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt (C.plan_bound kind)))

lemma gateTime_bound (kind : Fin 4) (a : Fin 4 → ℕ) (hz : Valid kind a) :
    gateTime C kind a ≤ 10000*((rawInstr kind a).encode.length+a 3+1) := by
  have hp := plan_cost_bound C kind a
  have ha := rawInstr_args_le kind a hz
  rw [gateTime,parseTime_length]
  omega

lemma tokenBits_length_le (a : Fin 4 → ℕ) (t : Token) :
    (tokenBits a t).length ≤ tokenCost a t := by
  cases t <;> simp [tokenBits,tokenCost,Main.Encoding.encNat_length] <;> omega

lemma bodyCode_length_bound (kind : Fin 4) (a : Fin 4 → ℕ) (hz : Valid kind a) :
    (bodyCode C kind a).length ≤ 10000*((rawInstr kind a).encode.length+a 3+1) := by
  have hp := plan_cost_bound C kind a
  have ha := rawInstr_args_le kind a hz
  rw [bodyCode,List.length_flatMap]
  have hb : ((C.plan kind).map (fun t => (tokenBits a t).length)).sum ≤
      ((C.plan kind).map (tokenCost a)).sum := List.sum_le_sum (fun t _ => tokenBits_length_le a t)
  omega

lemma gateCount_bound (kind : Fin 4) : gateCount C kind ≤ 2048 := by
  have h := sum_map_le (C.plan kind) tokenCount 1 (fun t _ => by cases t <;> simp [tokenCount])
  simp only [Nat.mul_one] at h
  exact h.trans (Nat.le_of_lt (C.plan_bound kind))

lemma bodyTime_bound (N : ℕ) (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = N) :
    bodyTime C rs ≤ 10000*((sourceBody rs).length+rs.length*(N+1)) := by
  induction rs with
  | nil => simp [bodyTime,sourceBody]
  | cons r rs ih =>
    have hg := gateTime_bound C r.1 r.2 (hv r (by simp)).1
    rw [(hv r (by simp)).2] at hg
    have hi := ih (fun q hq => hv q (by simp [hq]))
    simp only [bodyTime,List.map_cons,List.sum_cons,sourceBody,List.flatMap_cons,List.length_append,List.length_cons] at *
    have hm : (rs.length+1)*(N+1) = rs.length*(N+1)+(N+1) := by ring
    rw [hm]
    omega

lemma targetBody_length_bound (N : ℕ) (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = N) :
    (targetBody C rs).length ≤ 10000*((sourceBody rs).length+rs.length*(N+1)) := by
  induction rs with
  | nil => simp [targetBody,sourceBody]
  | cons r rs ih =>
    have hg := bodyCode_length_bound C r.1 r.2 (hv r (by simp)).1
    rw [(hv r (by simp)).2] at hg
    have hi := ih (fun q hq => hv q (by simp [hq]))
    simp only [targetBody,sourceBody,List.flatMap_cons,List.length_append,List.length_cons] at *
    have hm : (rs.length+1)*(N+1) = rs.length*(N+1)+(N+1) := by ring
    rw [hm]
    omega

lemma targetCount_bound (rs : List Recipe) : targetCount C rs ≤ 2048*rs.length := by
  induction rs with
  | nil => simp [targetCount]
  | cons r rs ih =>
    have h := gateCount_bound C r.1
    simp only [targetCount,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

def sourceHeader (m a o : ℕ) : Str := encNat m++encNat a++encNat o
def headerDelta : ℕ := C.headerOffset 0+C.headerOffset 1+C.headerOffset 2
def targetHeader (m a o : ℕ) : Str :=
  sourceHeader (m+C.headerOffset 0) (a+C.headerOffset 1) (o+C.headerOffset 2)
def sourceCode (m a o : ℕ) (rs : List Recipe) : Str := sourceHeader m a o++encNat rs.length++sourceBody rs
def targetCode (m a o : ℕ) (rs : List Recipe) : Str :=
  targetHeader C m a o++encNat (targetCount C rs)++targetBody C rs

def fullTime (m a o : ℕ) (rs : List Recipe) : ℕ :=
  2*(sourceHeader m a o).length+rs.length+bodyTime C rs+(targetBody C rs).length+targetCount C rs+(m+a)+headerDelta C+9

lemma sourceHeader_length (m a o : ℕ) : (sourceHeader m a o).length = m+a+o+3 := by
  simp [sourceHeader,Main.Encoding.encNat_length]
  omega

lemma targetHeader_length (m a o : ℕ) : (targetHeader C m a o).length = (sourceHeader m a o).length+headerDelta C := by
  simp only [targetHeader,sourceHeader_length,headerDelta]
  omega

lemma capture_first (m : ℕ) : capture 0 m (fun _ => []) = baseWires m := by
  funext j
  fin_cases j <;> simp [capture,baseWires]

lemma capture_second (m a : ℕ) : capture 1 a (baseWires m) = baseWires (m+a) := by
  funext j
  fin_cases j <;> simp [capture,baseWires]
  all_goals simpa only [Nat.add_comm] using (List.replicate_add (a := true) a m).symm

lemma capture_third (N o : ℕ) : capture 2 o (baseWires N) = baseWires N := by simp [capture]

lemma header_all_run (m a o : ℕ) (tail : Str) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[(sourceHeader m a o).length+3]
      (some (cfg C (.headerStart 0) none {input := sourceHeader m a o++tail})) =
      some (cfg C .discardCount (some false)
        {input := tail,header := (targetHeader C m a o).reverse,wires := baseWires (m+a)}) := by
  rw [show (sourceHeader m a o).length+3 = (o+2)+((a+2)+(m+2)) by rw [sourceHeader_length]; omega,
    Function.iterate_add_apply _ (o+2) ((a+2)+(m+2)),Function.iterate_add_apply _ (a+2) (m+2)]
  simp only [sourceHeader,List.append_assoc]
  rw [header_offset_run C 0 none {} m (encNat a++(encNat o++tail))]
  simp only [capture_first,List.append_nil]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[o+2]
    ((fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a+2]
      (some (cfg C (.headerStart 1) (some false)
        {input := encNat a++(encNat o++tail),header := (encNat (m+C.headerOffset 0)).reverse,wires := baseWires m}))) = _
  rw [header_offset_run C 1 (some false) {header := (encNat (m+C.headerOffset 0)).reverse,wires := baseWires m} a (encNat o++tail)]
  simp only [capture_second]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[o+2]
    (some (cfg C (.headerStart 2) (some false)
      {input := encNat o++tail,header := (encNat (a+C.headerOffset 1)).reverse++(encNat (m+C.headerOffset 0)).reverse,wires := baseWires (m+a)})) = _
  rw [header_offset_run C 2 (some false)
    {header := (encNat (a+C.headerOffset 1)).reverse++(encNat (m+C.headerOffset 0)).reverse,wires := baseWires (m+a)} o tail]
  simp only [capture_third,targetHeader,sourceHeader,List.reverse_append,List.append_assoc]
  rfl

lemma finish_all_run (H B : Str) (N : ℕ) (v : Option Bool) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[B.length+N+H.length+3]
      (some (cfg C (.finish 0) v {header := H.reverse,count := List.replicate N true,body := B.reverse})) =
      some (haltList (machine C) (H++encNat N++B)) := by
  rw [show B.length+N+H.length+3 = (H.reverse.length+1)+
      (((List.replicate N true).length+1)+(B.reverse.length+1)) by simp; omega,
    Function.iterate_add_apply _ (H.reverse.length+1) _,
    Function.iterate_add_apply _ ((List.replicate N true).length+1) _]
  rw [finish_body_run C v {header := H.reverse,count := List.replicate N true} B.reverse]
  simp only [List.reverse_reverse,List.append_nil]
  rw [finish_count_run C none {header := H.reverse,output := false::B} (List.replicate N true)]
  simp only [List.reverse_replicate]
  rw [finish_header_run C none {output := List.replicate N true++false::B} H.reverse]
  simp only [List.reverse_reverse,encNat,List.append_assoc,List.singleton_append]
  simp only [haltList,machine]
  congr 2
  funext k
  fin_cases k <;> rfl

abbrev transition : Option (machine C).Cfg → Option (machine C).Cfg := fun q => q.bind (machine C).step

lemma run_trans {n m : ℕ} {a b c : Option (machine C).Cfg}
    (hn : (transition C)^[n] a = b) (hm : (transition C)^[m] b = c) : (transition C)^[n+m] a = c := by
  rw [Nat.add_comm n m,Function.iterate_add_apply,hn,hm]

lemma full_run (m a o : ℕ) (rs : List Recipe)
    (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = m+a) :
    (transition C)^[fullTime C m a o rs] (some (initList (machine C) (sourceCode m a o rs))) =
      some (haltList (machine C) (targetCode C m a o rs)) := by
  have hi : initList (machine C) (sourceCode m a o rs) = cfg C (.headerStart 0) none {input := sourceCode m a o rs} := by
    simp only [initList,cfg,machine,Data.stacks]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hh := header_all_run C m a o (encNat rs.length++sourceBody rs)
  have hd := discard_run C (some false) {header := (targetHeader C m a o).reverse,wires := baseWires (m+a)} rs.length (sourceBody rs)
  have hb := body_run C (m+a) rs (some false) {header := (targetHeader C m a o).reverse,wires := baseWires (m+a)} [] rfl rfl hv
  simp only [List.append_nil,List.nil_append] at hh hd hb
  have he := gate_nil_step C (if rs = [] then some false else none)
    {header := (targetHeader C m a o).reverse,wires := baseWires (m+a),count := List.replicate (targetCount C rs) true,body := (targetBody C rs).reverse}
  change (transition C)^[1] (some (cfg C .gate (if rs = [] then some false else none)
    {header := (targetHeader C m a o).reverse,wires := baseWires (m+a),count := List.replicate (targetCount C rs) true,body := (targetBody C rs).reverse})) = _ at he
  have hc := clear_actual_run C 3 none
    {header := (targetHeader C m a o).reverse,wires := baseWires (m+a),count := List.replicate (targetCount C rs) true,body := (targetBody C rs).reverse}
    (m+a) (by simp [baseWires])
  have hz : Function.update (baseWires (m+a)) 3 [] = fun _ => [] := by
    funext j
    fin_cases j <;> simp [baseWires]
  simp only [hz,nextClear,Fin.isValue,Fin.reduceFinMk,Fin.reduceEq,ite_false] at hc
  have hf := finish_all_run C (targetHeader C m a o) (targetBody C rs) (targetCount C rs) none
  have h := run_trans C (run_trans C (run_trans C (run_trans C (run_trans C hh hd) hb) he) hc) hf
  rw [hi]
  convert h using 1 <;> simp only [fullTime,sourceCode,targetCode,List.append_assoc,targetHeader_length C] <;> congr 1 <;> omega

lemma fullTime_bound (m a o : ℕ) (rs : List Recipe)
    (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = m+a) :
    fullTime C m a o rs ≤ 100000*((sourceCode m a o rs).length+headerDelta C+1)^2 := by
  let L := (sourceCode m a o rs).length
  have hL : L = (sourceHeader m a o).length+(rs.length+1)+(sourceBody rs).length := by
    simp [L,sourceCode,Main.Encoding.encNat_length]
    omega
  have hH : (sourceHeader m a o).length ≤ L := by omega
  have hN : m+a ≤ L := by rw [sourceHeader_length] at hH; omega
  have hn : rs.length ≤ L := by omega
  have hB : (sourceBody rs).length ≤ L := by omega
  have hp := Nat.mul_le_mul hn (Nat.add_le_add_right hN 1)
  have ht := bodyTime_bound C (m+a) rs hv
  have hb := targetBody_length_bound C (m+a) rs hv
  have hc := targetCount_bound C rs
  change fullTime C m a o rs ≤ 100000*(L+headerDelta C+1)^2
  unfold fullTime
  nlinarith



end QMAPerfectCompleteness.Uniformity.FinitePlanCompilerQ


/-! ## Entry compiler `𝒢 → G₂`: exact real simulation (the method of Lemma 3.1 of Grewal–Rudolph) -/
section
open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false

namespace PerfCompQPS.W68.Entry
open QMAPerfectCompleteness QMAPerfectCompleteness.Main
open QMAPerfectCompleteness.Main.DyadicCompiler
open QMAPerfectCompleteness.Main.GateCompilation

/-- The data wires `w ↦ w + 1`, as an embedding. -/
def dataEmb (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  ⟨dataWire, fun i j hij => by
    apply Fin.ext
    have := congrArg Fin.val hij
    dsimp [dataWire] at this
    omega⟩

/-- The `S` gadget acts on the simulation wire `c`, the data wire and the ignored wire `d`. -/
def sPlacement {n : ℕ} (e : Fin 1 ↪ Fin n) : Fin 3 ↪ Fin (n + 2) :=
  ⟨![simulationWire n, dataWire (e 0), ignoredWire n], by
    intro i j hij
    have h0 := (e 0).isLt
    fin_cases i <;> fin_cases j <;>
      simp_all [simulationWire, dataWire, ignoredWire, Fin.mk.injEq,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> omega⟩

/-- `H ⊗ H` on the wires `0` (simulation) and `2` (ignored) of the local gadget register. -/
noncomputable def gadgetHH : Instr gatesG2 3 where
  gate := ⟨3, by decide⟩
  targets := show Fin 2 ↪ Fin 3 from
    ⟨![0,2], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩

/-- `CNOT` with control the local data wire `1` and target the simulation wire `0`. -/
noncomputable def gadgetCNOT : Instr gatesG2 3 where
  gate := ⟨1, by decide⟩
  targets := show Fin 2 ↪ Fin 3 from
    ⟨![1,0], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The real simulation of `S = diag(1, i)`: `Z` then `X` on the simulation wire, controlled by
the data wire; `CZ` is `(H ⊗ H) CNOT (H ⊗ H)` with the ignored wire absorbing the second `H`. -/
noncomputable def sGadget : List (Instr gatesG2 3) := [gadgetHH, gadgetCNOT, gadgetHH, gadgetCNOT]

/-- Compile one instruction over `𝒢 = [H, X, Toffoli, S]`. -/
noncomputable def compileInstrQ {n : ℕ} (i : Instr Gq n) : List (Instr gatesG2 (n + 2)) := by
  by_cases h0 : i.gate.val = 0
  · have hg : i.gate = (⟨0, by decide⟩ : Fin Gq.length) := Fin.ext h0
    let w : Fin (Gq.get i.gate).arity := ⟨0, by rw [hg]; decide⟩
    exact [⟨⟨3, by decide⟩, hadamardPlacement (i.targets w)⟩]
  · by_cases h1 : i.gate.val = 1
    · have hg : i.gate = (⟨1, by decide⟩ : Fin Gq.length) := Fin.ext h1
      let e : Fin 1 ↪ Fin n := (finCongr
        (show 1 = (Gq.get i.gate).arity by rw [hg]; rfl)).toEmbedding.trans i.targets
      exact [⟨⟨0, by decide⟩, e.trans (dataEmb n)⟩]
    · by_cases h2 : i.gate.val = 2
      · have hg : i.gate = (⟨2, by decide⟩ : Fin Gq.length) := Fin.ext h2
        let e : Fin 3 ↪ Fin n := (finCongr
          (show 3 = (Gq.get i.gate).arity by rw [hg]; rfl)).toEmbedding.trans i.targets
        exact [⟨⟨2, by decide⟩, e.trans (dataEmb n)⟩]
      · have hg : i.gate = (⟨3, by decide⟩ : Fin Gq.length) := by
          apply Fin.ext
          change i.gate.val = 3
          have hi := i.gate.isLt
          change i.gate.val < 4 at hi
          omega
        let e : Fin 1 ↪ Fin n := (finCongr
          (show 1 = (Gq.get i.gate).arity by rw [hg]; rfl)).toEmbedding.trans i.targets
        exact sGadget.map (Instr.mapWires (sPlacement e))

noncomputable def compileGatesQ {n : ℕ} (gs : List (Instr Gq n)) : List (Instr gatesG2 (n + 2)) :=
  gs.flatMap compileInstrQ

/-! ### Local gate identities -/

@[simp] theorem pairedH_matrix' : pairedH.matrix = hadamardTwoMatrix := by
  ext y x
  have hu : (∀ w : Fin 2, (∀ a : Fin 2, a ≠ w) → y w = x w) := by
    intro w h
    exact False.elim (h w rfl)
  change (if ∀ w : Fin 2, (∀ a : Fin 2, a ≠ w) → y w = x w then
      hadamardTwoMatrix y x else 0) = hadamardTwoMatrix y x
  exact if_pos hu

@[simp] theorem pairedH_circuit' : circuitMatrix [pairedH] = hadamardTwoMatrix := by
  simp [circuitMatrix]

theorem pairedH_semantics' : circuitMatrix [pairedH] =
    (hadamardMatrix ⊗ₖ hadamardMatrix).submatrix splitTwo splitTwo := by
  rw [pairedH_circuit']
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext y x
  change (if xor (y 0 && x 0) (y 1 && x 1) then -(1 / 2 : ℂ) else 1 / 2) =
    (if y 0 && x 0 then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
    (if y 1 && x 1 then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp [hs]

def hhQ3 : Matrix (Basis 3) (Basis 3) ℚ := fun y x =>
  if y 1 = x 1 then (if xor (y 0 && x 0) (y 2 && x 2) then -(1 / 2) else 1 / 2) else 0

def cnotQ3 : Matrix (Basis 3) (Basis 3) ℚ := fun y x =>
  if y 0 = xor (x 0) (x 1) ∧ y 1 = x 1 ∧ y 2 = x 2 then 1 else 0

/-- Apply `Z` then `X` to wire `0` exactly when wire `1` is set; wire `2` is untouched. -/
def sQuarterQ : Matrix (Basis 3) (Basis 3) ℚ := fun y x =>
  if y 0 = xor (x 0) (x 1) ∧ y 1 = x 1 ∧ y 2 = x 2 then (if x 0 && x 1 then -1 else 1) else 0

theorem gadgetHH_matrix : gadgetHH.matrix = hhQ3.map (Rat.cast : ℚ → ℂ) := by
  ext y x
  have hwire : (∀ w : Fin 3, (∀ a : Fin 2, (![0,2] : Fin 2 → Fin 3) a ≠ w) → y w = x w) ↔
      y 1 = x 1 := by
    simp [Fin.forall_fin_succ]
  change (if ∀ w : Fin 3, (∀ a : Fin 2, (![0,2] : Fin 2 → Fin 3) a ≠ w) → y w = x w then
    (if xor (y 0 && x 0) (y 2 && x 2) then -(1 / 2 : ℂ) else 1 / 2) else 0) =
    ((hhQ3 y x : ℚ) : ℂ)
  simp only [hwire]
  simp only [hhQ3]
  split_ifs <;> norm_num

theorem gadgetCNOT_matrix : gadgetCNOT.matrix = cnotQ3.map (Rat.cast : ℚ → ℂ) := by
  ext y x
  have hwire : (∀ w : Fin 3, (∀ a : Fin 2, (![1,0] : Fin 2 → Fin 3) a ≠ w) → y w = x w) ↔
      y 2 = x 2 := by
    simp [Fin.forall_fin_succ]
  change (if ∀ w : Fin 3, (∀ a : Fin 2, (![1,0] : Fin 2 → Fin 3) a ≠ w) → y w = x w then
    (if (y ∘ (![1,0] : Fin 2 → Fin 3)) = ![x 1, xor (x 0) (x 1)] then (1 : ℂ) else 0) else 0) =
    ((cnotQ3 y x : ℚ) : ℂ)
  simp only [hwire]
  simp only [cnotQ3, funext_iff, Fin.forall_fin_succ]
  by_cases h0 : y 0 = xor (x 0) (x 1) <;> by_cases h1 : y 1 = x 1 <;>
    by_cases h2 : y 2 = x 2 <;> simp_all

private theorem sum_basis_three (f : Basis 3 → ℚ) :
    ∑ z, f z = f ![false, false, false] + f ![false, false, true] + f ![false, true, false] +
      f ![false, true, true] + f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  have hu : (Finset.univ : Finset (Basis 3)) = {![false, false, false], ![false, false, true],
      ![false, true, false], ![false, true, true], ![true, false, false], ![true, false, true],
      ![true, true, false], ![true, true, true]} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

def flipC (x : Basis 3) : Basis 3 := ![xor (x 0) (x 1), x 1, x 2]

lemma flipC_involutive : Function.Involutive flipC := by
  intro x
  funext i
  fin_cases i <;> simp [flipC]

lemma cnotQ3_eq (y x : Basis 3) : cnotQ3 y x = if y = flipC x then 1 else 0 := by
  simp [cnotQ3, flipC, funext_iff, Fin.forall_fin_succ]

lemma cnotQ3_mul (M : Matrix (Basis 3) (Basis 3) ℚ) (y x : Basis 3) :
    (cnotQ3 * M) y x = M (flipC y) x := by
  simp only [Matrix.mul_apply, cnotQ3_eq]
  rw [Finset.sum_eq_single (flipC y)]
  · simp [flipC_involutive y]
  · intro z _ hz
    have hyz : y ≠ flipC z := fun h => hz (by rw [h, flipC_involutive z])
    simp [hyz]
  · simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem sGadget_identity_Q : cnotQ3 * hhQ3 * cnotQ3 * hhQ3 = sQuarterQ := by
  have ha : cnotQ3 * hhQ3 * cnotQ3 * hhQ3 = cnotQ3 * (hhQ3 * (cnotQ3 * hhQ3)) := by
    simp only [Matrix.mul_assoc]
  rw [ha]
  ext y x
  rw [cnotQ3_mul]
  change (∑ z : Basis 3, hhQ3 (flipC y) z * (cnotQ3 * hhQ3) z x) = sQuarterQ y x
  simp_rw [cnotQ3_mul]
  have hy : y = ![y 0, y 1, y 2] := by funext i; fin_cases i <;> rfl
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [hy, hx]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;>
    norm_num [sum_basis_three, hhQ3, sQuarterQ, flipC, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]

theorem sGadget_matrix : circuitMatrix sGadget = sQuarterQ.map (Rat.cast : ℚ → ℂ) := by
  have h := congrArg (fun M : Matrix (Basis 3) (Basis 3) ℚ => M.map (Rat.cast : ℚ → ℂ))
    sGadget_identity_Q
  simpa only [sGadget, circuitMatrix, Matrix.one_mul, gadgetHH_matrix, gadgetCNOT_matrix,
    Matrix.map_mul_ratCast] using h

end PerfCompQPS.W68.Entry
end

section
open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false

namespace PerfCompQPS.W68.Entry
open QMAPerfectCompleteness QMAPerfectCompleteness.Main
open QMAPerfectCompleteness.Main.DyadicCompiler
open QMAPerfectCompleteness.Main.GateCompilation

/-! ### Per-gate real-simulation identities -/

@[simp] theorem simulationMatrix_one' {n : ℕ} :
    simulationMatrix (1 : Matrix (Basis n) (Basis n) ℂ) (1 : Matrix Bool Bool ℂ) = 1 := by
  simp [simulationMatrix]

theorem simulationMatrix_mul' {n : ℕ} (A B : Matrix (Basis n) (Basis n) ℂ)
    (D E : Matrix Bool Bool ℂ) :
    simulationMatrix (A * B) (D * E) = simulationMatrix A D * simulationMatrix B E := by
  unfold simulationMatrix
  rw [Matrix.submatrix_mul_equiv _ _ (splitWires n) (splitWires n) (splitWires n),
    ← Matrix.mul_kronecker_mul, ← complexRealRep_mul]

theorem dataWire_injective' {n : ℕ} : Function.Injective (dataWire : Fin n → Fin (n + 2)) := by
  intro i j hij
  apply Fin.ext
  have := congrArg Fin.val hij
  dsimp [dataWire] at this
  omega

@[simp] theorem hadamardPlacement_data' {n : ℕ} (w : Fin n) :
    hadamardPlacement w 0 = dataWire w := rfl
@[simp] theorem hadamardPlacement_ignored' {n : ℕ} (w : Fin n) :
    hadamardPlacement w 1 = ignoredWire n := rfl
@[simp] theorem sPlacement_simulation {n : ℕ} (e : Fin 1 ↪ Fin n) :
    sPlacement e 0 = simulationWire n := rfl
@[simp] theorem sPlacement_data {n : ℕ} (e : Fin 1 ↪ Fin n) :
    sPlacement e 1 = dataWire (e 0) := rfl
@[simp] theorem sPlacement_ignored {n : ℕ} (e : Fin 1 ↪ Fin n) :
    sPlacement e 2 = ignoredWire n := rfl

theorem wire_cases' {n : ℕ} (w : Fin (n + 2)) :
    w = simulationWire n ∨ w = ignoredWire n ∨ ∃ v : Fin n, w = dataWire v := by
  by_cases hc : w.val = 0
  · exact Or.inl (Fin.ext hc)
  by_cases hd : w.val = n + 1
  · exact Or.inr (Or.inl (Fin.ext hd))
  refine Or.inr (Or.inr ⟨⟨w.val - 1, by have := w.isLt; omega⟩, ?_⟩)
  apply Fin.ext
  dsimp [dataWire]
  omega

theorem hadamard_mask' {n : ℕ} (w : Fin n) (y x : Basis (n + 2)) :
    (∀ v, (∀ a, hadamardPlacement w a ≠ v) → y v = x v) ↔
      y (simulationWire n) = x (simulationWire n) ∧
      ∀ v : Fin n, w ≠ v → y (dataWire v) = x (dataWire v) := by
  constructor
  · intro h
    constructor
    · apply h
      intro a
      fin_cases a <;> simp [hadamardPlacement, dataWire, ignoredWire, simulationWire, Fin.mk.injEq]
    · intro v hv
      apply h
      intro a
      fin_cases a
      · simpa using (fun heq => hv (dataWire_injective' heq) : dataWire w ≠ dataWire v)
      · intro heq
        have hh := congrArg Fin.val heq
        have hvlt := v.isLt
        change n + 1 = v.val + 1 at hh
        omega
  · rintro ⟨hc, hd⟩ v hv
    rcases wire_cases' v with rfl | rfl | ⟨a,rfl⟩
    · exact hc
    · exact False.elim (hv 1 (hadamardPlacement_ignored' w))
    · apply hd
      intro heq
      exact hv 0 (by simpa [heq])

theorem s_mask {n : ℕ} (e : Fin 1 ↪ Fin n) (y x : Basis (n + 2)) :
    (∀ v, (∀ a, sPlacement e a ≠ v) → y v = x v) ↔
      ∀ v : Fin n, (∀ a, e a ≠ v) → y (dataWire v) = x (dataWire v) := by
  constructor
  · intro h v hv
    apply h
    intro a
    fin_cases a
    · intro heq
      have hh := congrArg Fin.val heq
      change (0 : ℕ) = v.val + 1 at hh
      omega
    · simpa using (fun heq => hv 0 (dataWire_injective' heq) : dataWire (e 0) ≠ dataWire v)
    · intro heq
      have hh := congrArg Fin.val heq
      have hvlt := v.isLt
      change n + 1 = v.val + 1 at hh
      omega
  · intro h v hv
    rcases wire_cases' v with rfl | rfl | ⟨a,rfl⟩
    · exact False.elim (hv 0 (sPlacement_simulation e))
    · exact False.elim (hv 2 (sPlacement_ignored e))
    · apply h
      intro b hb
      fin_cases b
      change e 0 = a at hb
      exact hv 1 (by rw [sPlacement_data, hb])

theorem data_mask {n : ℕ} (y x : Basis (n + 2)) :
    (∀ v, (∀ a, dataEmb n a ≠ v) → y v = x v) ↔
      y (simulationWire n) = x (simulationWire n) ∧ y (ignoredWire n) = x (ignoredWire n) := by
  constructor
  · intro h
    constructor
    · apply h
      intro a heq
      have hh := congrArg Fin.val heq
      change a.val + 1 = 0 at hh
      omega
    · apply h
      intro a heq
      have hh := congrArg Fin.val heq
      have ha := a.isLt
      change a.val + 1 = n + 1 at hh
      omega
  · rintro ⟨hc, hd⟩ v hv
    rcases wire_cases' v with rfl | rfl | ⟨a, rfl⟩
    · exact hc
    · exact hd
    · exact False.elim (hv a rfl)

lemma hh_factor' (y x : Basis 2) : hadamardTwoMatrix y x =
    bitHadamard (y 0) (x 0) * bitHadamard (y 1) (x 1) := by
  have h := congrArg (fun M : Matrix (Basis 2) (Basis 2) ℂ => M y x) pairedH_semantics'
  rw [pairedH_circuit'] at h
  exact h

lemma complexRealRep_real_apply' {ι κ : Type*} (A : Matrix ι κ ℂ)
    (hA : ∀ i j, (A i j).im = 0) (c d : Bool) (i : ι) (j : κ) :
    complexRealRep A (c,i) (d,j) = if c = d then A i j else 0 := by
  have hreal : ((A i j).re : ℂ) = A i j := by
    apply Complex.ext
    · rfl
    · simp [hA]
  cases c <;> cases d <;> simp [complexRealRep, RealSimulation.realRep, hA, hreal]

lemma outside_and_target_eq' {r n : ℕ} (e : Fin r ↪ Fin n) (y x : Basis n) :
    ((∀ v, (∀ a, e a ≠ v) → y v = x v) ∧ (∀ a, y (e a) = x (e a))) ↔ y = x := by
  constructor
  · rintro ⟨hout, he⟩
    apply (CircuitProof.splitTargets e).injective
    exact Prod.ext (funext he) ((CircuitProof.unaffected_iff e x y).mp hout)
  · intro h
    subst y
    simp

lemma ratCast_ite' (P : Prop) [Decidable P] (a b : ℚ) :
    ((if P then a else b : ℚ) : ℂ) = if P then (a : ℂ) else (b : ℂ) := by
  split_ifs <;> rfl

lemma ite_mul_indicator' (P Q : Prop) [Decidable P] [Decidable Q] (a : ℂ) :
    (if P then a else 0) * (if Q then 1 else 0) = if P ∧ Q then a else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

lemma complexRealRep_phase_diagonal' {ι : Type*} [DecidableEq ι] (p : ι → Bool)
    (c d : Bool) (y x : ι) :
    complexRealRep (Matrix.diagonal (fun x => if p x then Complex.I else 1)) (c,y) (d,x) =
      if y = x ∧ c = xor d (p x) then (if d && p x then -1 else 1) else 0 := by
  by_cases h : y = x
  · subst y
    cases c <;> cases d <;> cases hx : p x <;>
      simp [complexRealRep, RealSimulation.realRep, Matrix.diagonal_apply, hx]
  · cases c <;> cases d <;>
      simp [complexRealRep, RealSimulation.realRep, Matrix.diagonal_apply, h]

/-! #### `H` -/

lemma sourceH_apply' {n : ℕ} (e : Fin 1 ↪ Fin n) (y x : Basis n) :
    (⟨⟨0,by decide⟩,e⟩ : Instr Gq n).matrix y x =
      if ∀ v : Fin n, e 0 ≠ v → y v = x v then bitHadamard (y (e 0)) (x (e 0)) else 0 := by
  change (if ∀ w : Fin n, (∀ a : Fin 1, e a ≠ w) → y w = x w then
    hadamardMatrix (y ∘ e) (x ∘ e) else 0) = _
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

lemma sourceH_real' {n : ℕ} (e : Fin 1 ↪ Fin n) (y x : Basis n) :
    ((⟨⟨0,by decide⟩,e⟩ : Instr Gq n).matrix y x).im = 0 := by
  rw [sourceH_apply']
  simp only [bitHadamard, Matrix.of_apply]
  split_ifs <;> simp

theorem compileInstrQ_H_simulation {n : ℕ} (e : Fin 1 ↪ Fin n) :
    circuitMatrix (compileInstrQ (⟨⟨0,by decide⟩,e⟩ : Instr Gq n)) =
      simulationMatrix (⟨⟨0,by decide⟩,e⟩ : Instr Gq n).matrix bitHadamard := by
  have h1 : compileInstrQ (⟨⟨0,by decide⟩,e⟩ : Instr Gq n) =
      [pairedH].map (Instr.mapWires (hadamardPlacement (e 0))) := rfl
  rw [h1, ReversibleGadgets.circuitMatrix_mapWires, pairedH_circuit']
  ext y x
  rw [ReversibleGadgets.placeMatrix_apply]
  change (if ∀ v, (∀ a, hadamardPlacement (e 0) a ≠ v) → y v = x v then
      hadamardTwoMatrix (y ∘ hadamardPlacement (e 0)) (x ∘ hadamardPlacement (e 0)) else 0) =
    complexRealRep (⟨⟨0,by decide⟩,e⟩ : Instr Gq n).matrix
      (y (simulationWire n), fun v => y (dataWire v))
      (x (simulationWire n), fun v => x (dataWire v)) *
      bitHadamard (y (ignoredWire n)) (x (ignoredWire n))
  rw [complexRealRep_real_apply' _ (sourceH_real' e), sourceH_apply']
  simp only [hadamard_mask', hh_factor', Function.comp_apply,
    hadamardPlacement_data', hadamardPlacement_ignored']
  split_ifs <;> simp_all

/-! #### Classical gates `X`, Toffoli -/

theorem real_place_simulation {n : ℕ} (A : Matrix (Basis n) (Basis n) ℂ)
    (hA : ∀ i j, (A i j).im = 0) :
    ReversibleGadgets.placeMatrix (dataEmb n) A = simulationMatrix A 1 := by
  ext y x
  rw [ReversibleGadgets.placeMatrix_apply]
  change (if ∀ v, (∀ a, dataEmb n a ≠ v) → y v = x v then
      A (fun v => y (dataWire v)) (fun v => x (dataWire v)) else 0) =
    complexRealRep A (y (simulationWire n), fun v => y (dataWire v))
      (x (simulationWire n), fun v => x (dataWire v)) *
      (if y (ignoredWire n) = x (ignoredWire n) then 1 else 0)
  rw [complexRealRep_real_apply' _ hA]
  by_cases hc : y (simulationWire n) = x (simulationWire n) <;>
    by_cases hd : y (ignoredWire n) = x (ignoredWire n) <;> simp [data_mask, hc, hd]

lemma sourceX_real {n : ℕ} (e : Fin 1 ↪ Fin n) (y x : Basis n) :
    ((⟨⟨1,by decide⟩,e⟩ : Instr Gq n).matrix y x).im = 0 := by
  change (if ∀ w : Fin n, (∀ a : Fin 1, e a ≠ w) → y w = x w then
    classicalMatrix (fun x : Basis 1 => ![!x 0]) (y ∘ e) (x ∘ e) else 0).im = 0
  simp only [classicalMatrix, Matrix.of_apply]
  split_ifs <;> simp

lemma sourceT_real {n : ℕ} (e : Fin 3 ↪ Fin n) (y x : Basis n) :
    ((⟨⟨2,by decide⟩,e⟩ : Instr Gq n).matrix y x).im = 0 := by
  change (if ∀ w : Fin n, (∀ a : Fin 3, e a ≠ w) → y w = x w then
    classicalMatrix (fun x : Basis 3 => ![x 0, x 1, xor (x 2) (x 0 && x 1)]) (y ∘ e) (x ∘ e)
      else 0).im = 0
  simp only [classicalMatrix, Matrix.of_apply]
  split_ifs <;> simp

theorem compileInstrQ_X_simulation {n : ℕ} (e : Fin 1 ↪ Fin n) :
    circuitMatrix (compileInstrQ (⟨⟨1,by decide⟩,e⟩ : Instr Gq n)) =
      simulationMatrix (⟨⟨1,by decide⟩,e⟩ : Instr Gq n).matrix 1 := by
  have h1 : compileInstrQ (⟨⟨1,by decide⟩,e⟩ : Instr Gq n) =
      [(⟨⟨0,by decide⟩,e⟩ : Instr gatesG2 n)].map (Instr.mapWires (dataEmb n)) := rfl
  have h2 : (⟨⟨0,by decide⟩,e⟩ : Instr gatesG2 n).matrix =
      (⟨⟨1,by decide⟩,e⟩ : Instr Gq n).matrix := rfl
  rw [h1, ReversibleGadgets.circuitMatrix_mapWires]
  simp only [circuitMatrix, Matrix.one_mul]
  rw [h2]
  exact real_place_simulation _ (sourceX_real e)

theorem compileInstrQ_T_simulation {n : ℕ} (e : Fin 3 ↪ Fin n) :
    circuitMatrix (compileInstrQ (⟨⟨2,by decide⟩,e⟩ : Instr Gq n)) =
      simulationMatrix (⟨⟨2,by decide⟩,e⟩ : Instr Gq n).matrix 1 := by
  have h1 : compileInstrQ (⟨⟨2,by decide⟩,e⟩ : Instr Gq n) =
      [(⟨⟨2,by decide⟩,e⟩ : Instr gatesG2 n)].map (Instr.mapWires (dataEmb n)) := rfl
  have h2 : (⟨⟨2,by decide⟩,e⟩ : Instr gatesG2 n).matrix =
      (⟨⟨2,by decide⟩,e⟩ : Instr Gq n).matrix := rfl
  rw [h1, ReversibleGadgets.circuitMatrix_mapWires]
  simp only [circuitMatrix, Matrix.one_mul]
  rw [h2]
  exact real_place_simulation _ (sourceT_real e)

/-! #### `S` -/

lemma sourceS_apply {n : ℕ} (e : Fin 1 ↪ Fin n) (y x : Basis n) :
    (⟨⟨3,by decide⟩,e⟩ : Instr Gq n).matrix y x =
      if y = x then (if x (e 0) then Complex.I else 1) else 0 := by
  have heq : (∀ a, y (e a) = x (e a)) ↔ y ∘ e = x ∘ e := by
    exact ⟨fun h => funext h, fun h a => congrFun h a⟩
  have hiff := outside_and_target_eq' e y x
  rw [heq] at hiff
  change (if ∀ v, (∀ a, e a ≠ v) → y v = x v then
    (if y ∘ e = x ∘ e then (if x (e 0) then Complex.I else 1) else 0) else 0) = _
  rw [← ite_and]
  simp only [hiff]

lemma sourceS_diagonal {n : ℕ} (e : Fin 1 ↪ Fin n) :
    (⟨⟨3,by decide⟩,e⟩ : Instr Gq n).matrix =
      Matrix.diagonal (fun x : Basis n => if x (e 0) then Complex.I else 1) := by
  ext y x
  rw [sourceS_apply]
  by_cases h : y = x <;> simp [Matrix.diagonal_apply, h]

theorem compileInstrQ_S_simulation {n : ℕ} (e : Fin 1 ↪ Fin n) :
    circuitMatrix (compileInstrQ (⟨⟨3,by decide⟩,e⟩ : Instr Gq n)) =
      simulationMatrix (⟨⟨3,by decide⟩,e⟩ : Instr Gq n).matrix 1 := by
  have h1 : compileInstrQ (⟨⟨3,by decide⟩,e⟩ : Instr Gq n) =
      sGadget.map (Instr.mapWires (sPlacement e)) := rfl
  rw [h1, ReversibleGadgets.circuitMatrix_mapWires, sGadget_matrix]
  ext y x
  rw [ReversibleGadgets.placeMatrix_apply]
  change (if ∀ v, (∀ a, sPlacement e a ≠ v) → y v = x v then
      ((sQuarterQ (y ∘ sPlacement e) (x ∘ sPlacement e) : ℚ) : ℂ) else 0) =
    complexRealRep (⟨⟨3,by decide⟩,e⟩ : Instr Gq n).matrix
      (y (simulationWire n), fun v => y (dataWire v))
      (x (simulationWire n), fun v => x (dataWire v)) *
      (if y (ignoredWire n) = x (ignoredWire n) then 1 else 0)
  rw [sourceS_diagonal, complexRealRep_phase_diagonal']
  simp only [sQuarterQ, Function.comp_apply, sPlacement_simulation, sPlacement_data,
    sPlacement_ignored, s_mask]
  simp only [ratCast_ite', Rat.cast_neg, Rat.cast_one, Rat.cast_zero]
  rw [ite_mul_indicator']
  simp only [← ite_and]
  have hdata := outside_and_target_eq' e (fun v => y (dataWire v)) (fun v => x (dataWire v))
  have hlocal : (∀ a : Fin 1, y (dataWire (e a)) = x (dataWire (e a))) ↔
      y (dataWire (e 0)) = x (dataWire (e 0)) := by
    simp only [Fin.forall_fin_one]
  rw [hlocal] at hdata
  have hcond :
      ((∀ v : Fin n, (∀ a, e a ≠ v) → y (dataWire v) = x (dataWire v)) ∧
        (y (simulationWire n) = xor (x (simulationWire n)) (x (dataWire (e 0))) ∧
          y (dataWire (e 0)) = x (dataWire (e 0)) ∧
          y (ignoredWire n) = x (ignoredWire n))) ↔
      (((fun v => y (dataWire v)) = (fun v => x (dataWire v)) ∧
        y (simulationWire n) = xor (x (simulationWire n)) (x (dataWire (e 0)))) ∧
          y (ignoredWire n) = x (ignoredWire n)) := by tauto
  simp only [hcond]

/-- Every source gate is simulated exactly; only `H` rotates the ignored wire. -/
theorem compileInstrQ_simulation {n : ℕ} (i : Instr Gq n) :
    circuitMatrix (compileInstrQ i) = simulationMatrix i.matrix
      (bitHadamard ^ (if i.gate.val = 0 then 1 else 0)) := by
  rcases i with ⟨g,e⟩
  fin_cases g
  · change Fin 1 ↪ Fin n at e
    simpa using compileInstrQ_H_simulation e
  · change Fin 1 ↪ Fin n at e
    simpa using compileInstrQ_X_simulation e
  · change Fin 3 ↪ Fin n at e
    simpa using compileInstrQ_T_simulation e
  · change Fin 1 ↪ Fin n at e
    simpa using compileInstrQ_S_simulation e

theorem compileGatesQ_simulation {n : ℕ} (gs : List (Instr Gq n)) :
    circuitMatrix (compileGatesQ gs) = simulationMatrix (circuitMatrix gs)
      (bitHadamard ^ (gs.countP fun i => i.gate.val == 0)) := by
  induction gs with
  | nil => simp [compileGatesQ, circuitMatrix]
  | cons i gs ih =>
    have hc : (i :: gs).countP (fun i => i.gate.val == 0) =
        gs.countP (fun i => i.gate.val == 0) + (if i.gate.val = 0 then 1 else 0) := by
      by_cases h : i.gate.val = 0 <;> simp [List.countP_cons, h]
    change circuitMatrix (compileInstrQ i ++ compileGatesQ gs) = _
    rw [BlockProof.circuitMatrix_append, ih, compileInstrQ_simulation, ← simulationMatrix_mul',
      ← pow_add, hc]
    rfl

end PerfCompQPS.W68.Entry
end

section
open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false

namespace PerfCompQPS.W68.Entry
open QMAPerfectCompleteness QMAPerfectCompleteness.Main
open QMAPerfectCompleteness.Main.DyadicCompiler
open QMAPerfectCompleteness.Main.GateCompilation

/-! ### The compiled verifier -/

def compiledWireEquivQ (V : Verifier Gq) :
    Fin (V.proofQubits + V.ancillaQubits + 2) ≃
      Fin ((V.proofQubits + 1) + (V.ancillaQubits + 1)) := finCongr (by omega)

/-- The simulation wire `c` joins the proof register, the ignored wire `d` the ancillas. -/
noncomputable def compileVerifierQ (V : Verifier Gq) : Verifier gatesG2 where
  proofQubits := V.proofQubits + 1
  ancillaQubits := V.ancillaQubits + 1
  gates := (compileGatesQ V.gates).map (Instr.mapWires (compiledWireEquivQ V).toEmbedding)
  output := ⟨V.output.val + 1, by have := V.output.isLt; omega⟩

def compiledBasisQ (V : Verifier Gq) :
    Basis ((V.proofQubits + 1) + (V.ancillaQubits + 1)) ≃
      Basis (V.proofQubits + V.ancillaQubits + 2) :=
  Equiv.arrowCongr (compiledWireEquivQ V).symm (Equiv.refl Bool)

def wireLayoutQ (V : Verifier Gq) : (compileVerifierQ V).Wire ≃ (Bool × V.Wire) × Bool :=
  (compiledBasisQ V).trans (splitWires (V.proofQubits + V.ancillaQubits))

lemma placeMatrix_of_equiv' {r n : ℕ} (e : Fin r ≃ Fin n) (A : Matrix (Basis r) (Basis r) ℂ) :
    ReversibleGadgets.placeMatrix e.toEmbedding A =
      A.submatrix (fun x => x ∘ e) (fun x => x ∘ e) := by
  ext y x
  rw [ReversibleGadgets.placeMatrix_apply]
  have hmask : ∀ w, (∀ a, e a ≠ w) → y w = x w := by
    intro w h
    exact False.elim (h (e.symm w) (e.apply_symm_apply w))
  change (if ∀ w, (∀ a, e a ≠ w) → y w = x w then A (y ∘ e) (x ∘ e) else 0) = A (y ∘ e) (x ∘ e)
  exact if_pos hmask

theorem compileVerifierQ_unitary (V : Verifier Gq) :
    (compileVerifierQ V).unitary =
      (simulationMatrix V.unitary (bitHadamard ^ (V.gates.countP fun i => i.gate.val == 0))).submatrix
        (compiledBasisQ V) (compiledBasisQ V) := by
  change circuitMatrix ((compileGatesQ V.gates).map
    (Instr.mapWires (compiledWireEquivQ V).toEmbedding)) = _
  rw [ReversibleGadgets.circuitMatrix_mapWires, compileGatesQ_simulation, placeMatrix_of_equiv']
  rfl

theorem wireLayoutQ_initial (V : Verifier Gq) (p : Basis (V.proofQubits + 1)) :
    wireLayoutQ V ((compileVerifierQ V).initialState p) =
      ((p 0, V.initialState (Fin.tail p)), false) := by
  apply Prod.ext
  · apply Prod.ext
    · change (Fin.append p (fun _ : Fin (V.ancillaQubits + 1) => false))
        (Fin.castAdd (V.ancillaQubits + 1) (0 : Fin (V.proofQubits + 1))) = p 0
      rw [Fin.append_left]
    · funext w
      refine Fin.addCases (fun j => ?_) (fun j => ?_) w
      · change (Fin.append p (fun _ : Fin (V.ancillaQubits + 1) => false))
          (Fin.castAdd (V.ancillaQubits + 1) j.succ) =
          (Fin.append (Fin.tail p) (fun _ : Fin V.ancillaQubits => false))
            (Fin.castAdd V.ancillaQubits j)
        simp [Fin.append_left, Fin.tail]
      · change (Fin.append p (fun _ : Fin (V.ancillaQubits + 1) => false))
          ⟨V.proofQubits + j.val + 1, by have := j.isLt; omega⟩ =
          (Fin.append (Fin.tail p) (fun _ : Fin V.ancillaQubits => false))
            (Fin.natAdd V.proofQubits j)
        have hi : (⟨V.proofQubits + j.val + 1, by have := j.isLt; omega⟩ :
            Fin ((V.proofQubits + 1) + (V.ancillaQubits + 1))) =
            Fin.natAdd (V.proofQubits + 1) j.castSucc := by apply Fin.ext; simp; omega
        rw [hi, Fin.append_right, Fin.append_right]
  · change (Fin.append p (fun _ : Fin (V.ancillaQubits + 1) => false))
      ⟨V.proofQubits + V.ancillaQubits + 1, by omega⟩ = false
    have hi : (⟨V.proofQubits + V.ancillaQubits + 1, by omega⟩ :
        Fin ((V.proofQubits + 1) + (V.ancillaQubits + 1))) =
        Fin.natAdd (V.proofQubits + 1) (Fin.last V.ancillaQubits) := by
      apply Fin.ext
      simp
      omega
    rw [hi, Fin.append_right]

lemma ancillaZero_real' (V : Verifier Gq) (y : V.Wire) (p : V.Proof) :
    (V.ancillaZero y p).im = 0 := by
  simp only [Verifier.ancillaZero, Matrix.of_apply]
  split_ifs <;> simp

theorem compileVerifierQ_ancillaZero (V : Verifier Gq) :
    (compileVerifierQ V).ancillaZero =
      (complexRealRep V.ancillaZero ⊗ₖ ignoredZero).submatrix (wireLayoutQ V)
        (proofLayout V.proofQubits) := by
  ext y p
  change Basis (V.proofQubits + 1) at p
  have hiff : y = (compileVerifierQ V).initialState p ↔
      (wireLayoutQ V y).1.1 = p 0 ∧
      (wireLayoutQ V y).1.2 = V.initialState (Fin.tail p) ∧ (wireLayoutQ V y).2 = false := by
    rw [← (wireLayoutQ V).apply_eq_iff_eq, wireLayoutQ_initial]
    simp only [Prod.ext_iff, and_assoc]
  change (if y = (compileVerifierQ V).initialState p then (1 : ℂ) else 0) =
    complexRealRep V.ancillaZero ((wireLayoutQ V y).1.1, (wireLayoutQ V y).1.2) (p 0, Fin.tail p) *
      (if (wireLayoutQ V y).2 = false then 1 else 0)
  rw [complexRealRep_real_apply' _ (ancillaZero_real' V)]
  simp only [Verifier.ancillaZero, Matrix.of_apply]
  by_cases hc : (wireLayoutQ V y).1.1 = p 0 <;>
    by_cases hw : (wireLayoutQ V y).1.2 = V.initialState (Fin.tail p) <;>
    by_cases hd : (wireLayoutQ V y).2 = false <;> simp [hiff,hc,hw,hd]

lemma complexRealRep_diagonal_real' {ι : Type*} [DecidableEq ι] (f : ι → ℂ)
    (hf : ∀ i, (f i).im = 0) :
    complexRealRep (Matrix.diagonal f) = Matrix.diagonal (fun p : Bool × ι => f p.2) := by
  have hdiag : ∀ i j, ((Matrix.diagonal f) i j).im = 0 := by
    intro i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply,h,hf]
  ext ⟨c,y⟩ ⟨d,x⟩
  rw [complexRealRep_real_apply' _ hdiag]
  by_cases hc : c = d <;> by_cases hx : y = x <;> simp [Matrix.diagonal_apply,hc,hx]

lemma diagonal_kronecker_identity' {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (f : ι → ℂ) :
    Matrix.diagonal f ⊗ₖ (1 : Matrix κ κ ℂ) = Matrix.diagonal (fun p : ι × κ => f p.1) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hi : i = j <;> by_cases ha : a = b <;>
    simp [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply, hi,ha]

theorem compileVerifierQ_acceptProjector (V : Verifier Gq) :
    (compileVerifierQ V).acceptProjector =
      (complexRealRep V.acceptProjector ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (wireLayoutQ V) (wireLayoutQ V) := by
  have hreal : ∀ w : V.Wire, (if w V.output then (1 : ℂ) else 0).im = 0 := by
    intro w; split_ifs <;> simp
  rw [show V.acceptProjector = Matrix.diagonal (fun w : V.Wire => if w V.output then 1 else 0) from rfl,
    complexRealRep_diagonal_real' _ hreal, diagonal_kronecker_identity']
  ext y x
  by_cases h : y = x
  · subst x
    simp only [Verifier.acceptProjector, Matrix.diagonal_apply_eq, Matrix.submatrix_apply]
    rfl
  · simp [Verifier.acceptProjector, Matrix.diagonal_apply,h,(wireLayoutQ V).injective.ne h]

theorem bitHadamard_unitary' : bitHadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  have heq : bitHadamard = hadamardMatrix.submatrix singletonBit singletonBit := rfl
  rw [heq]
  exact CircuitProof.submatrix_unitary singletonBit _ hadamardMatrix_mem_unitaryGroup

lemma ignoredZero_gram' : ignoredZeroᴴ * ignoredZero = (1 : Matrix Unit Unit ℂ) := by
  ext i j
  cases i
  cases j
  simp [ignoredZero, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma compileVerifierQ_unitary_layout (V : Verifier Gq) :
    (compileVerifierQ V).unitary =
      (complexRealRep V.unitary ⊗ₖ (bitHadamard ^ (V.gates.countP fun i => i.gate.val == 0))).submatrix
        (wireLayoutQ V) (wireLayoutQ V) := by
  rw [compileVerifierQ_unitary]
  rfl

/-- The acceptance operator of the compiled verifier is the real representation `R(E)` of the
source acceptance operator on the enlarged proof register. -/
theorem compileVerifierQ_acceptanceOperator (V : Verifier Gq) :
    (compileVerifierQ V).acceptanceOperator =
      (complexRealRep V.acceptanceOperator).submatrix (splitProof V.proofQubits)
        (splitProof V.proofQubits) := by
  let D := bitHadamard ^ (V.gates.countP fun i => i.gate.val == 0)
  have hD : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (pow_mem bitHadamard_unitary' _)
  have haux : ignoredZeroᴴ * Dᴴ * (1 : Matrix Bool Bool ℂ) * D * ignoredZero = 1 := by
    rw [Matrix.mul_one]
    calc
      _ = ignoredZeroᴴ * (Dᴴ * D) * ignoredZero := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD, Matrix.mul_one, ignoredZero_gram']
  have hmain : complexRealRep V.acceptanceOperator =
      (complexRealRep V.ancillaZero)ᴴ * (complexRealRep V.unitary)ᴴ *
        complexRealRep V.acceptProjector * complexRealRep V.unitary *
          complexRealRep V.ancillaZero := by
    simp only [Verifier.acceptanceOperator, complexRealRep_mul, complexRealRep_conjTranspose]
  have hcompressed : (compileVerifierQ V).acceptanceOperator =
      (complexRealRep V.acceptanceOperator ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix
        (proofLayout V.proofQubits) (proofLayout V.proofQubits) := by
    change (compileVerifierQ V).ancillaZeroᴴ * (compileVerifierQ V).unitaryᴴ *
      (compileVerifierQ V).acceptProjector * (compileVerifierQ V).unitary *
      (compileVerifierQ V).ancillaZero = _
    rw [compileVerifierQ_ancillaZero, compileVerifierQ_unitary_layout,
      compileVerifierQ_acceptProjector]
    change ((complexRealRep V.ancillaZero ⊗ₖ ignoredZero).submatrix
      (wireLayoutQ V) (proofLayout V.proofQubits))ᴴ *
      ((complexRealRep V.unitary ⊗ₖ D).submatrix (wireLayoutQ V) (wireLayoutQ V))ᴴ *
      ((complexRealRep V.acceptProjector ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (wireLayoutQ V) (wireLayoutQ V)) *
      ((complexRealRep V.unitary ⊗ₖ D).submatrix (wireLayoutQ V) (wireLayoutQ V)) *
      ((complexRealRep V.ancillaZero ⊗ₖ ignoredZero).submatrix (wireLayoutQ V)
        (proofLayout V.proofQubits)) = _
    simp only [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
    rw [← hmain, haux]
  rw [hcompressed]
  ext p q
  simp [Matrix.submatrix_apply, proofLayout, splitProof]

end PerfCompQPS.W68.Entry
end

section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
set_option backward.isDefEq.respectTransparency false

namespace PerfCompQPS.W68.Entry
open QMAPerfectCompleteness QMAPerfectCompleteness.Main
open QMAPerfectCompleteness.Main.DyadicCompiler
open VerifierAnalysis CyclicProof

/-! ### Thresholds are preserved -/

/-- The honest proof `ρ` becomes `R(ρ)/2`. -/
noncomputable def simulatedDensityQ (V : Verifier Gq) (ρ : Matrix V.Proof V.Proof ℂ) :
    Matrix (compileVerifierQ V).Proof (compileVerifierQ V).Proof ℂ :=
  (((1 / 2 : ℂ) • complexRealRep ρ)).submatrix
    (splitProof V.proofQubits) (splitProof V.proofQubits)

theorem simulatedDensityQ_state (V : Verifier Gq) (ρ : Matrix V.Proof V.Proof ℂ)
    (hρ : V.IsProofState ρ) : (compileVerifierQ V).IsProofState (simulatedDensityQ V ρ) := by
  constructor
  · exact ((complexRealRep_posSemidef ρ hρ.1).smul
      (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ 1/2)).submatrix _
  · calc
      (simulatedDensityQ V ρ).trace = (((1/2 : ℂ) • complexRealRep ρ)).trace :=
        trace_submatrix_equiv _ (splitProof V.proofQubits)
      _ = 1 := by
        rw [Matrix.trace_smul, complexRealRep_trace, hρ.2]
        norm_num

theorem simulatedDensityQ_acceptProb (V : Verifier Gq) (ρ : Matrix V.Proof V.Proof ℂ) :
    (compileVerifierQ V).acceptProb (simulatedDensityQ V ρ) = V.acceptProb ρ := by
  have hm : (compileVerifierQ V).acceptanceOperator * simulatedDensityQ V ρ =
      (complexRealRep V.acceptanceOperator * ((1/2 : ℂ) • complexRealRep ρ)).submatrix
        (splitProof V.proofQubits) (splitProof V.proofQubits) := by
    rw [compileVerifierQ_acceptanceOperator]
    exact Matrix.submatrix_mul_equiv _ _ _ (splitProof V.proofQubits) _
  calc
    (compileVerifierQ V).acceptProb (simulatedDensityQ V ρ) =
        (complexRealRep V.acceptanceOperator * ((1/2 : ℂ) • complexRealRep ρ)).trace.re := by
      unfold Verifier.acceptProb
      rw [hm]
      exact congrArg Complex.re (trace_submatrix_equiv _ (splitProof V.proofQubits))
    _ = V.acceptProb ρ := by
      rw [Matrix.mul_smul, ← complexRealRep_mul, Matrix.trace_smul, complexRealRep_trace]
      simp [Verifier.acceptProb]

theorem compileVerifierQ_acceptsSome (V : Verifier Gq) (c : ℝ)
    (hyes : V.AcceptsSomeProof c) : (compileVerifierQ V).AcceptsSomeProof c := by
  obtain ⟨ρ,hρ,hc⟩ := hyes
  exact ⟨simulatedDensityQ V ρ, simulatedDensityQ_state V ρ hρ,
    by simpa only [simulatedDensityQ_acceptProb] using hc⟩

theorem source_soundness_effectQ (V : Verifier Gq) (hno : V.AcceptsAllProofsAtMost (1/3)) :
    (((1/3 : ℂ) • (1 : Matrix V.Proof V.Proof ℂ)) - V.acceptanceOperator).PosSemidef := by
  have hHerm : (((1/3 : ℂ) • (1 : Matrix V.Proof V.Proof ℂ)) - V.acceptanceOperator).IsHermitian :=
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint (1/3 : ℂ) by simp [IsSelfAdjoint])).sub
      (acceptance_hermitian V)
  have hquad := DiagonalProof.quadratic_le_of_opNorm_le V.acceptanceOperator (1/3)
    (acceptance_opNorm_le V hno)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro v
  apply Complex.nonneg_iff.mpr
  refine ⟨?_, (hHerm.im_star_dotProduct_mulVec_self v).symm⟩
  have hs : star v ⬝ᵥ v = ((euclidNorm v ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_comm]
    simpa [pureDensity, Matrix.trace_vecMulVec] using pureDensity_trace v
  have hb := hquad v
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hs, Complex.mul_re, ← Complex.ofReal_pow] using sub_nonneg.mpr hb

theorem compiled_soundness_effectQ (V : Verifier Gq) (hno : V.AcceptsAllProofsAtMost (1/3)) :
    (((1/3 : ℂ) • (1 : Matrix (compileVerifierQ V).Proof (compileVerifierQ V).Proof ℂ)) -
      (compileVerifierQ V).acceptanceOperator).PosSemidef := by
  have h := (complexRealRep_posSemidef _ (source_soundness_effectQ V hno)).submatrix
    (splitProof V.proofQubits)
  rw [complexRealRep_sub, show (1/3 : ℂ) = ((1/3 : ℝ) : ℂ) by norm_num,
    complexRealRep_real_smul, complexRealRep_one, Matrix.submatrix_sub,
    Matrix.submatrix_smul] at h
  simpa [Matrix.submatrix_one_equiv, ← compileVerifierQ_acceptanceOperator] using h

theorem compileVerifierQ_acceptsAll (V : Verifier Gq)
    (hno : V.AcceptsAllProofsAtMost (1/3)) :
    (compileVerifierQ V).AcceptsAllProofsAtMost (1/3) := by
  intro ρ hρ
  have h := trace_mul_posSemidef_nonneg _ ρ (compiled_soundness_effectQ V hno) hρ.1
  change ((compileVerifierQ V).acceptanceOperator * ρ).trace.re ≤ (1/3 : ℝ)
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, hρ.2] at h
  norm_num at h
  linarith

end PerfCompQPS.W68.Entry
end

section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Turing StateTransition

namespace PerfCompQPS.W68.Entry
open QMAPerfectCompleteness QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat)

/-! ### Executable code level of the entry compiler -/

/-- The arity table of `𝒢 = [H, X, Toffoli, S]`. -/
def gqTable : List ℕ := [1,1,3,1]

theorem gqTable_correct : RawEncoding.CorrectTable gqTable Gq := by
  intro g
  fin_cases g <;> rfl

/-- The numeric instruction table of the entry compiler (`n` is the source wire count). -/
def compileTagsQ (n : ℕ) : RawEncoding.Instruction → List RawEncoding.Instruction
  | ⟨0,[w]⟩ => [⟨3,[w+1,n+1]⟩]
  | ⟨1,[w]⟩ => [⟨0,[w+1]⟩]
  | ⟨2,[a,b,c]⟩ => [⟨2,[a+1,b+1,c+1]⟩]
  | ⟨3,[w]⟩ => [⟨3,[0,n+1]⟩, ⟨1,[w+1,0]⟩, ⟨3,[0,n+1]⟩, ⟨1,[w+1,0]⟩]
  | _ => []

def compileRawQ (V : RawEncoding.Circuit) : RawEncoding.Circuit :=
  ⟨V.proofQubits+1, V.ancillaQubits+1, V.output+1,
    V.gates.flatMap (compileTagsQ (V.proofQubits+V.ancillaQubits))⟩

theorem compileInstrQ_erase {n : ℕ} (i : Instr Gq n) :
    (compileInstrQ i).map RawEncoding.eraseInstr = compileTagsQ n (RawEncoding.eraseInstr i) := by
  rcases i with ⟨g,t⟩
  fin_cases g <;> rfl

theorem compileRawQ_erase (V : Verifier Gq) :
    compileRawQ (RawEncoding.eraseVerifier V) = RawEncoding.eraseVerifier (compileVerifierQ V) := by
  simp only [compileRawQ, RawEncoding.eraseVerifier, compileVerifierQ, List.flatMap_map]
  congr 1
  have he : ∀ j : Fin (V.proofQubits+V.ancillaQubits+2),
      ((compiledWireEquivQ V).toEmbedding j).val = id j.val := by intro j; rfl
  rw [HTCompiler.erase_mapGates _ id he]
  have hid (gs : List RawEncoding.Instruction) : HTCompiler.placeTags id gs = gs := by
    simp [HTCompiler.placeTags, List.map_id]
  rw [hid]
  simp only [compileGatesQ, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact (compileInstrQ_erase i).symm

/-- The entry compiler on binary strings, with a fixed fallback on malformed input. -/
def executableCompileQ (s : List Bool) : List Bool :=
  RawEncoding.compile gqTable compileRawQ ⟨0,1,0,[]⟩ s

theorem executableCompileQ_encode (V : Verifier Gq) :
    executableCompileQ V.encode = (compileVerifierQ V).encode :=
  RawEncoding.compile_encode gqTable gqTable_correct _ _ _ compileRawQ_erase V

/-! ### The finite-plan machine of the entry compiler -/
namespace TM
open Uniformity

abbrev Token := Uniformity.FinitePlanCompilerQ.Token

def emitRef (j : Fin 4) (offset : ℕ) : List Token :=
  List.replicate offset (.bit true) ++ [.addr j]

def hhTag : List Token := [.count, .bit true, .bit true, .bit true, .bit false]
def cnotTag : List Token := [.count, .bit true, .bit false]

def plan (kind : Fin 4) : List Token :=
  if kind = 0 then hhTag ++ emitRef 0 1 ++ emitRef 3 1
  else if kind = 1 then [.count, .bit false] ++ emitRef 0 1
  else if kind = 2 then
    [.count, .bit true, .bit true, .bit false] ++ emitRef 0 1 ++ emitRef 1 1 ++ emitRef 2 1
  else hhTag ++ [.bit false] ++ emitRef 3 1 ++ cnotTag ++ emitRef 0 1 ++ [.bit false] ++
    hhTag ++ [.bit false] ++ emitRef 3 1 ++ cnotTag ++ emitRef 0 1 ++ [.bit false]

def config : Uniformity.FinitePlanCompilerQ.Config where
  plan := plan
  headerOffset := ![1,1,1]
  plan_bound kind := by fin_cases kind <;> decide

lemma config_delta : Uniformity.FinitePlanCompilerQ.headerDelta config = 3 := rfl

lemma plan_bits (kind : Fin 4) (a : Fin 4 → ℕ) :
    Uniformity.FinitePlanCompilerQ.bodyCode config kind a =
      (compileTagsQ (a 3) (Uniformity.FinitePlanCompilerQ.rawInstr kind a)).flatMap
        RawEncoding.Instruction.encode := by
  fin_cases kind <;> simp [Uniformity.FinitePlanCompilerQ.bodyCode, config, plan, hhTag, cnotTag,
    emitRef, Uniformity.FinitePlanCompilerQ.tokenBits, compileTagsQ,
    Uniformity.FinitePlanCompilerQ.rawInstr, RawEncoding.Instruction.encode, encNat,
    List.append_assoc, List.replicate_succ]

lemma plan_count (kind : Fin 4) (a : Fin 4 → ℕ) :
    Uniformity.FinitePlanCompilerQ.gateCount config kind =
      (compileTagsQ (a 3) (Uniformity.FinitePlanCompilerQ.rawInstr kind a)).length := by
  fin_cases kind <;> simp [Uniformity.FinitePlanCompilerQ.gateCount, config, plan, hhTag, cnotTag,
    emitRef, Uniformity.FinitePlanCompilerQ.tokenCount, compileTagsQ,
    Uniformity.FinitePlanCompilerQ.rawInstr, encNat]

noncomputable def instrRecipe {n : ℕ} (N : ℕ) (i : Instr Gq n) :
    Uniformity.FinitePlanCompilerQ.Recipe :=
  (⟨i.gate.val, by have h := i.gate.isLt; change i.gate.val < 4 at h; exact h⟩,
    fun j => if j = 3 then N else ((RawEncoding.eraseInstr i).wires[j.val]?).getD 0)

lemma instrRecipe_valid {n : ℕ} (N : ℕ) (i : Instr Gq n) :
    (instrRecipe N i).Valid ∧ (instrRecipe N i).2 3 = N := by
  rcases i with ⟨g,t⟩
  fin_cases g <;> simp [instrRecipe, Uniformity.FinitePlanCompilerQ.Recipe.Valid,
    Uniformity.FinitePlanCompilerQ.Valid, RawEncoding.eraseInstr, List.ofFn_succ]

lemma rawInstr_instrRecipe {n : ℕ} (N : ℕ) (i : Instr Gq n) :
    Uniformity.FinitePlanCompilerQ.rawInstr (instrRecipe N i).1 (instrRecipe N i).2 =
      RawEncoding.eraseInstr i := by
  rcases i with ⟨g,t⟩
  fin_cases g <;> rfl

lemma instrRecipe_count {n : ℕ} (N : ℕ) (i : Instr Gq n) :
    Uniformity.FinitePlanCompilerQ.gateCount config (instrRecipe N i).1 =
      (compileTagsQ N (RawEncoding.eraseInstr i)).length := by
  rw [plan_count (instrRecipe N i).1 (instrRecipe N i).2, (instrRecipe_valid N i).2,
    rawInstr_instrRecipe]

lemma instrRecipe_bodyCode {n : ℕ} (N : ℕ) (i : Instr Gq n) :
    Uniformity.FinitePlanCompilerQ.bodyCode config (instrRecipe N i).1 (instrRecipe N i).2 =
      (compileTagsQ N (RawEncoding.eraseInstr i)).flatMap RawEncoding.Instruction.encode := by
  rw [plan_bits, (instrRecipe_valid N i).2, rawInstr_instrRecipe]

lemma sourceCode_verifier (V : Verifier Gq) :
    Uniformity.FinitePlanCompilerQ.sourceCode V.proofQubits V.ancillaQubits V.output.val
      (V.gates.map (instrRecipe (V.proofQubits+V.ancillaQubits))) = V.encode := by
  simp only [Uniformity.FinitePlanCompilerQ.sourceCode, Uniformity.FinitePlanCompilerQ.sourceHeader,
    Uniformity.FinitePlanCompilerQ.sourceBody, List.flatMap_map, Function.comp_def,
    rawInstr_instrRecipe, RawEncoding.eraseInstr_encode, List.length_map]
  simp only [Verifier.encode, encodeGates, List.append_assoc]

lemma targetCode_verifier (V : Verifier Gq) :
    Uniformity.FinitePlanCompilerQ.targetCode config V.proofQubits V.ancillaQubits V.output.val
      (V.gates.map (instrRecipe (V.proofQubits+V.ancillaQubits))) =
        (compileVerifierQ V).encode := by
  calc
    _ = (compileRawQ (RawEncoding.eraseVerifier V)).encode := by
      simp only [Uniformity.FinitePlanCompilerQ.targetCode,
        Uniformity.FinitePlanCompilerQ.targetHeader, Uniformity.FinitePlanCompilerQ.sourceHeader,
        Uniformity.FinitePlanCompilerQ.targetCount, Uniformity.FinitePlanCompilerQ.targetBody,
        List.map_map, List.flatMap_map, Function.comp_def, instrRecipe_count,
        instrRecipe_bodyCode, compileRawQ, RawEncoding.eraseVerifier, RawEncoding.Circuit.encode,
        List.length_flatMap, List.flatMap_assoc, List.append_assoc]
      rfl
    _ = _ := by rw [compileRawQ_erase, RawEncoding.eraseVerifier_encode]

noncomputable def timePolynomial : Polynomial ℕ := 100000*(Polynomial.X+4)^2

noncomputable def outputs_verifier (V : Verifier Gq) :
    TM2OutputsInTime (Uniformity.FinitePlanCompilerQ.machine config) V.encode
      (some (executableCompileQ V.encode)) (timePolynomial.eval V.encode.length) where
  steps := Uniformity.FinitePlanCompilerQ.fullTime config V.proofQubits V.ancillaQubits
    V.output.val (V.gates.map (instrRecipe (V.proofQubits+V.ancillaQubits)))
  evals_in_steps := by
    rw [executableCompileQ_encode, ← targetCode_verifier V, ← sourceCode_verifier V]
    exact Uniformity.FinitePlanCompilerQ.full_run config _ _ _ _ (by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
      exact instrRecipe_valid _ i)
  steps_le_m := by
    have h := Uniformity.FinitePlanCompilerQ.fullTime_bound config V.proofQubits V.ancillaQubits
      V.output.val (V.gates.map (instrRecipe (V.proofQubits+V.ancillaQubits)))
      (by intro r hr; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr; exact instrRecipe_valid _ i)
    simpa only [sourceCode_verifier, config_delta, timePolynomial, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Nat.add_assoc, show (3+1 : ℕ) = 4 from rfl] using h

theorem uniformOnVerifierCodes :
    ClassTransport.UniformOnVerifierCodes Gq executableCompileQ := by
  intro gen V hgen henc
  obtain ⟨hf⟩ := hgen
  refine ⟨Uniformity.BinaryComposition.computableContinuation hf
    (Uniformity.FinitePlanCompilerQ.machine config) (Equiv.refl Bool) (Equiv.refl Bool)
    timePolynomial ?_⟩
  intro x
  simpa only [Equiv.refl, List.map_id_fun, henc x, id_eq, executableCompileQ] using
    outputs_verifier (V x)

end TM

/-- Entry inclusion: verifiers over `𝒢` compile to verifiers over `G₂` with the same thresholds. -/
theorem entry_class (c : ℝ) : QMAClass Gq c (1/3) ⊆ QMAClass gatesG2 c (1/3) :=
  ClassTransport.transport compileVerifierQ executableCompileQ executableCompileQ_encode
    TM.uniformOnVerifierCodes (fun V => compileVerifierQ_acceptsSome V c)
    compileVerifierQ_acceptsAll

end PerfCompQPS.W68.Entry
end

/-! ## Exit compiler -/
section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Matrix
open Turing StateTransition

namespace PerfCompQPS.W68.Exit
open QMAPerfectCompleteness QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat)

/-! ### Exit compiler `G₂ → 𝒢`: the exact `G₂ → HT` compiler followed by re-indexing `HT ⊆ 𝒢`. -/

/-- `HT = [H, Toffoli]` gate positions inside `𝒢 = [H, X, Toffoli, S]`. -/
noncomputable def reIdx (g : Fin gatesHT.length) : Fin Gq.length :=
  if g.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩

theorem reIdx_arity (g : Fin gatesHT.length) :
    (Gq.get (reIdx g)).arity = (gatesHT.get g).arity := by
  fin_cases g <;> rfl

/-- The same gate, read as an instruction over `𝒢`. -/
noncomputable def reInstr {n : ℕ} (i : Instr gatesHT n) : Instr Gq n :=
  ⟨reIdx i.gate, (finCongr (reIdx_arity i.gate)).toEmbedding.trans i.targets⟩

theorem reInstr_matrix {n : ℕ} (i : Instr gatesHT n) : (reInstr i).matrix = i.matrix := by
  rcases i with ⟨g, t⟩
  fin_cases g <;> rfl

theorem circuitMatrix_reInstr {n : ℕ} (gs : List (Instr gatesHT n)) :
    circuitMatrix (gs.map reInstr) = circuitMatrix gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, circuitMatrix, ih, reInstr_matrix]

/-- An `HT` verifier read as a verifier over `𝒢`. -/
noncomputable def reVerifier (W : Verifier gatesHT) : Verifier Gq where
  proofQubits := W.proofQubits
  ancillaQubits := W.ancillaQubits
  gates := W.gates.map reInstr
  output := W.output

theorem reVerifier_acceptanceOperator (W : Verifier gatesHT) :
    (reVerifier W).acceptanceOperator = W.acceptanceOperator := by
  have hu : (reVerifier W).unitary = W.unitary := circuitMatrix_reInstr W.gates
  unfold Verifier.acceptanceOperator
  rw [hu]
  rfl

/-- The exit compiler. -/
noncomputable def compileVerifier (V : Verifier gatesG2) : Verifier Gq :=
  reVerifier (HTCompiler.compileVerifier V)

theorem compileVerifier_acceptanceOperator (V : Verifier gatesG2) :
    (compileVerifier V).acceptanceOperator = V.acceptanceOperator := by
  show (reVerifier (HTCompiler.compileVerifier V)).acceptanceOperator = _
  rw [reVerifier_acceptanceOperator, HTCompiler.compileVerifier_acceptanceOperator]

/-! ### Executable code level -/

def remapGate (g : ℕ) : ℕ := if g = 0 then 0 else 2

def remapRaw (i : RawEncoding.Instruction) : RawEncoding.Instruction := ⟨remapGate i.gate, i.wires⟩

def remapCircuit (C : RawEncoding.Circuit) : RawEncoding.Circuit :=
  ⟨C.proofQubits, C.ancillaQubits, C.output, C.gates.map remapRaw⟩

def compileRawInstr (n : ℕ) (i : RawEncoding.Instruction) : List RawEncoding.Instruction :=
  (HTCompiler.compileRawInstr n i).map remapRaw

def compileRaw (V : RawEncoding.Circuit) : RawEncoding.Circuit :=
  remapCircuit (HTCompiler.compileRaw V)

theorem erase_reInstr {n : ℕ} (i : Instr gatesHT n) :
    RawEncoding.eraseInstr (reInstr i) = remapRaw (RawEncoding.eraseInstr i) := by
  rcases i with ⟨g, t⟩
  fin_cases g <;> rfl

theorem compileRaw_erase (V : Verifier gatesG2) :
    compileRaw (RawEncoding.eraseVerifier V) = RawEncoding.eraseVerifier (compileVerifier V) := by
  rw [compileRaw, HTCompiler.compileRaw_erase]
  simp only [remapCircuit, RawEncoding.eraseVerifier, compileVerifier, reVerifier, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact (erase_reInstr i).symm

def executableCompile (s : List Bool) : List Bool :=
  RawEncoding.compile RawEncoding.g2Table compileRaw ⟨0,1,0,[]⟩ s

theorem executableCompile_encode (V : Verifier gatesG2) :
    executableCompile V.encode = (compileVerifier V).encode :=
  RawEncoding.compile_encode RawEncoding.g2Table RawEncoding.g2Table_correct _ _ _ compileRaw_erase V

/-! ### The finite-plan machine for the exit compiler -/
namespace TM
open Uniformity

abbrev Token := Uniformity.FinitePlanCompiler.Token

def tagsPlan (address : ℕ → List Token) (gs : List RawEncoding.Instruction) : List Token :=
  gs.flatMap (fun i => [.count] ++ (encNat (remapGate i.gate)).map
    Uniformity.FinitePlanCompiler.Token.bit ++ i.wires.flatMap address)

def plan (kind : Fin 4) : List Token :=
  if kind = 0 then tagsPlan HTCompiler.TM.xAddress HTCompiler.xTags
  else if kind = 1 then tagsPlan HTCompiler.TM.cnotAddress HTCompiler.cnotTags
  else if kind = 2 then [.count, .bit true, .bit true, .bit false, .addr 0, .addr 1, .addr 2]
  else [.count, .bit false, .addr 0, .count, .bit false, .addr 1]

def config : Uniformity.FinitePlanCompiler.Config where
  plan := plan
  headerOffset := ![0,3,0]
  plan_bound kind := by fin_cases kind <;> decide

lemma config_delta : Uniformity.FinitePlanCompiler.headerDelta config = 3 := rfl

lemma plan_bits (kind : Fin 4) (a : Fin 4 → ℕ) :
    Uniformity.FinitePlanCompiler.bodyCode config kind a =
      (compileRawInstr (a 3) (Uniformity.FinitePlanCompiler.rawInstr kind a)).flatMap
        RawEncoding.Instruction.encode := by
  fin_cases kind <;> simp [Uniformity.FinitePlanCompiler.bodyCode, config, plan, tagsPlan,
    HTCompiler.TM.xAddress, HTCompiler.TM.cnotAddress, HTCompiler.TM.emitRef,
    Uniformity.FinitePlanCompiler.tokenBits, compileRawInstr, HTCompiler.compileRawInstr,
    Uniformity.FinitePlanCompiler.rawInstr, HTCompiler.placeTags, HTCompiler.xTags,
    HTCompiler.cnotTags, HTCompiler.czTags, HTCompiler.quarterTags, remapRaw, remapGate,
    RawEncoding.Instruction.encode, encNat, List.append_assoc, List.replicate_succ]

lemma plan_count (kind : Fin 4) (a : Fin 4 → ℕ) :
    Uniformity.FinitePlanCompiler.gateCount config kind =
      (compileRawInstr (a 3) (Uniformity.FinitePlanCompiler.rawInstr kind a)).length := by
  fin_cases kind <;> simp [Uniformity.FinitePlanCompiler.gateCount, config, plan, tagsPlan,
    HTCompiler.TM.xAddress, HTCompiler.TM.cnotAddress, HTCompiler.TM.emitRef,
    Uniformity.FinitePlanCompiler.tokenCount, compileRawInstr, HTCompiler.compileRawInstr,
    Uniformity.FinitePlanCompiler.rawInstr, HTCompiler.placeTags, HTCompiler.xTags,
    HTCompiler.cnotTags, HTCompiler.czTags, HTCompiler.quarterTags, remapRaw, remapGate, encNat]

lemma instrRecipe_count {n : ℕ} (N : ℕ) (i : Instr gatesG2 n) :
    Uniformity.FinitePlanCompiler.gateCount config (HTCompiler.TM.instrRecipe N i).1 =
      (compileRawInstr N (RawEncoding.eraseInstr i)).length := by
  rw [plan_count (HTCompiler.TM.instrRecipe N i).1 (HTCompiler.TM.instrRecipe N i).2,
    (HTCompiler.TM.instrRecipe_valid N i).2, HTCompiler.TM.rawInstr_instrRecipe]

lemma instrRecipe_bodyCode {n : ℕ} (N : ℕ) (i : Instr gatesG2 n) :
    Uniformity.FinitePlanCompiler.bodyCode config (HTCompiler.TM.instrRecipe N i).1
        (HTCompiler.TM.instrRecipe N i).2 =
      (compileRawInstr N (RawEncoding.eraseInstr i)).flatMap RawEncoding.Instruction.encode := by
  rw [plan_bits, (HTCompiler.TM.instrRecipe_valid N i).2, HTCompiler.TM.rawInstr_instrRecipe]

lemma targetCode_verifier (V : Verifier gatesG2) :
    Uniformity.FinitePlanCompiler.targetCode config V.proofQubits V.ancillaQubits V.output.val
      (V.gates.map (HTCompiler.TM.instrRecipe (V.proofQubits+V.ancillaQubits))) =
        (compileVerifier V).encode := by
  calc
    _ = (compileRaw (RawEncoding.eraseVerifier V)).encode := by
      simp only [Uniformity.FinitePlanCompiler.targetCode, Uniformity.FinitePlanCompiler.targetHeader,
        Uniformity.FinitePlanCompiler.sourceHeader, Uniformity.FinitePlanCompiler.targetCount,
        Uniformity.FinitePlanCompiler.targetBody, List.map_map, List.flatMap_map, Function.comp_def,
        instrRecipe_count, instrRecipe_bodyCode, compileRaw, remapCircuit, HTCompiler.compileRaw,
        RawEncoding.eraseVerifier, RawEncoding.Circuit.encode, List.length_flatMap, List.length_map,
        List.map_flatMap, compileRawInstr, List.flatMap_assoc, List.append_assoc]
      rfl
    _ = _ := by rw [compileRaw_erase, RawEncoding.eraseVerifier_encode]

noncomputable def outputs_verifier (V : Verifier gatesG2) :
    TM2OutputsInTime (Uniformity.FinitePlanCompiler.machine config) V.encode
      (some (executableCompile V.encode)) (HTCompiler.TM.timePolynomial.eval V.encode.length) where
  steps := Uniformity.FinitePlanCompiler.fullTime config V.proofQubits V.ancillaQubits V.output.val
    (V.gates.map (HTCompiler.TM.instrRecipe (V.proofQubits+V.ancillaQubits)))
  evals_in_steps := by
    rw [executableCompile_encode, ← targetCode_verifier V, ← HTCompiler.TM.sourceCode_verifier V]
    exact Uniformity.FinitePlanCompiler.full_run config _ _ _ _ (by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact HTCompiler.TM.instrRecipe_valid _ i)
  steps_le_m := by
    have h := Uniformity.FinitePlanCompiler.fullTime_bound config V.proofQubits V.ancillaQubits
      V.output.val (V.gates.map (HTCompiler.TM.instrRecipe (V.proofQubits+V.ancillaQubits)))
      (by intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          exact HTCompiler.TM.instrRecipe_valid _ i)
    simpa only [HTCompiler.TM.sourceCode_verifier, config_delta, HTCompiler.TM.timePolynomial,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Nat.add_assoc, show (3+1 : ℕ) = 4 from rfl] using h

theorem uniformOnVerifierCodes :
    ClassTransport.UniformOnVerifierCodes gatesG2 executableCompile := by
  intro gen V hgen henc
  obtain ⟨hf⟩ := hgen
  refine ⟨Uniformity.BinaryComposition.computableContinuation hf
    (Uniformity.FinitePlanCompiler.machine config) (Equiv.refl Bool) (Equiv.refl Bool)
    HTCompiler.TM.timePolynomial ?_⟩
  intro x
  simpa only [Equiv.refl, List.map_id_fun, henc x, id_eq, executableCompile] using outputs_verifier (V x)

end TM

/-- Exit inclusion: perfect-completeness classes over `G₂` embed into those over `𝒢`. -/
theorem exit_class (s : ℝ) : QMAClass gatesG2 1 s ⊆ QMAClass Gq 1 s := by
  apply ClassTransport.transport compileVerifier executableCompile executableCompile_encode
    TM.uniformOnVerifierCodes
  · intro V h
    obtain ⟨ρ, hρ, hc⟩ := h
    refine ⟨ρ, hρ, ?_⟩
    unfold Verifier.acceptProb
    rw [compileVerifier_acceptanceOperator]
    exact hc
  · intro V h ρ hρ
    unfold Verifier.acceptProb
    rw [compileVerifier_acceptanceOperator]
    exact h ρ hρ

end PerfCompQPS.W68.Exit

end

/-! ## Class-level assembly -/
section
namespace PerfCompQPS.W68.Glue
open QMAPerfectCompleteness QMAPerfectCompleteness.Main

/-- Monotonicity of `QMA_G(c, s)`: larger completeness and smaller soundness are stronger. -/
theorem qma_mono {G : GateSet} {c c' s s' : ℝ} (hc : c' ≤ c) (hs : s ≤ s') :
    QMAClass G c s ⊆ QMAClass G c' s' := by
  rintro L ⟨gen, V, hgen, henc, hyes, hno⟩
  refine ⟨gen, V, hgen, henc, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨ρ, hρ, hacc⟩ := hyes x hx
    exact ⟨ρ, hρ, le_trans hc hacc⟩
  · intro ρ hρ
    exact le_trans (hno x hx ρ hρ) hs

/-- Parallel repetition of a perfectly complete `G₂` verifier, `n` copies. -/
theorem rep_class (n : ℕ) (hn : 0 < n) :
    QMAClass gatesG2 1 (1 - 1/576) ⊆ QMAClass gatesG2 1 ((1 - 1/576) ^ n) := by
  apply ClassTransport.transport (fun V => Repetition.Circuit.verifier V n)
    (Repetition.Encoding.executableCompile n)
    (fun V => Repetition.Encoding.executableCompile_encode V n)
    (Repetition.CompilerTM.uniformOnVerifierCodes n hn)
  · exact fun V => Repetition.CircuitProof.verifier_completeness V n
  · intro V hno ρ hρ
    exact Repetition.CircuitProof.verifier_soundness V n (1 - 1/576) (by norm_num) hno ρ hρ

theorem count_1152 : ((1 : ℝ) - 1/576) ^ 1152 ≤ 1/3 := by
  have h := Repetition.repetition_count_576
  have h0 : (0 : ℝ) ≤ (1 - 1/576) ^ 576 := by positivity
  calc ((1 : ℝ) - 1/576) ^ 1152 = (((1 : ℝ) - 1/576) ^ 576) ^ 2 := by rw [← pow_mul]
    _ ≤ (1/2) ^ 2 := by gcongr
    _ ≤ 1/3 := by norm_num

/-- `QMA_{G₂}(2/3, 1/3) ⊆ QMA_𝒢(1, 1/3)`: the cyclic verifier, 1152-fold repetition, exit compiler. -/
theorem g2_to_gq_perfect : QMAClass gatesG2 (2/3) (1/3) ⊆ QMAClass PerfCompQPS.Gq 1 (1/3) := by
  intro L hL
  have h1 := CyclicRecipe.class_reduction hL
  have h2 := rep_class 1152 (by norm_num) h1
  have h3 := qma_mono (le_refl 1) count_1152 h2
  exact PerfCompQPS.W68.Exit.exit_class (1/3) h3

end PerfCompQPS.W68.Glue
end

open PerfCompQPS QMAPerfectCompleteness.Main

theorem solution : QMAClass Gq (3 / 4) (1 / 4) ⊆ QMAClass Gq 1 (1 - 1 / 2 ^ 16) := by
  intro L hL
  have h0 : L ∈ QMAClass Gq (2/3) (1/3) :=
    PerfCompQPS.W68.Glue.qma_mono (by norm_num) (by norm_num) hL
  have h1 := PerfCompQPS.W68.Entry.entry_class (2/3) h0
  have h2 := QMAPerfectCompleteness.Main.CyclicRecipe.class_reduction h1
  have h3 := PerfCompQPS.W68.Glue.qma_mono (le_refl 1)
    (by norm_num : (1 : ℝ) - 1/576 ≤ 1 - 1 / 2 ^ 16) h2
  exact PerfCompQPS.W68.Exit.exit_class _ h3
