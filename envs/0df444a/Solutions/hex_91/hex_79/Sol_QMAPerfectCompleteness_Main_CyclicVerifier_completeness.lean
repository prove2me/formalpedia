-- Prove2me | solution 1 for QMAPerfectCompleteness.Main.CyclicVerifier.completeness
-- status  : ACCEPTED   (prove)
-- author  : @Dorian Rudolph
-- created : 2026-11-14T17:25:42.323205+00:00
-- url     : https://prove2.me/submissions/1617ff71-c081-4e37-ae90-f2a715938e17

/- Generated from Solutions.CyclicVerifier by authoritative Stage-2 skeleton subtraction.
Original explanatory text, declaration names and scoped commands are retained.
Only selected proof cuts, import rewrites and fact-indexed platform edits are applied. -/
import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Definitions.hex_7f.hex_70.Def_QMAPerfectCompleteness_Main_BlockEncoding
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Init.Data.BitVec.Bitblast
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
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_73.hex_42.Def_QMAPerfectCompleteness_Proof_ClockCircuits
import Definitions.hex_a1.hex_47.Def_QMAPerfectCompleteness_Proof_CoherentAcceptance
import Definitions.hex_e2.hex_59.Def_QMAPerfectCompleteness_Proof_CoherentCertificate
import Definitions.hex_51.hex_3f.Def_QMAPerfectCompleteness_Proof_CoherentReadout
import Definitions.hex_18.hex_3b.Def_QMAPerfectCompleteness_Proof_ComparisonCircuits
import Definitions.hex_ca.hex_8f.Def_QMAPerfectCompleteness_Proof_ControlCircuits
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_23.hex_8a.Def_QMAPerfectCompleteness_Proof_CyclicVerifier
import Definitions.hex_56.hex_11.Def_QMAPerfectCompleteness_Proof_Dyadic
import Definitions.hex_e9.hex_8d.Def_QMAPerfectCompleteness_Proof_DynamicBlockCompiler
import Definitions.hex_b9.hex_5f.Def_QMAPerfectCompleteness_Proof_DynamicRangeLayout
import Definitions.hex_ed.hex_77.Def_QMAPerfectCompleteness_Proof_EqualityCircuits
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_81.hex_c1.Def_QMAPerfectCompleteness_Proof_IndexHadamards
import Definitions.hex_09.hex_a7.Def_QMAPerfectCompleteness_Proof_PointwiseSetup
import Definitions.hex_d8.hex_f4.Def_QMAPerfectCompleteness_Proof_RegisterCopies
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_93.hex_af.Def_QMAPerfectCompleteness_Proof_ThresholdLayout
import Definitions.hex_62.hex_63.Def_QMAPerfectCompleteness_Proof_ThresholdPreparation
import Definitions.hex_67.hex_5f.Def_QMAPerfectCompleteness_Proof_VariableAddition
import Definitions.hex_eb.hex_45.Def_QMAPerfectCompleteness_Proof_VariableComparison
import Definitions.hex_33.hex_82.Def_QMAPerfectCompleteness_Proof_VariableEquality
import Definitions.hex_21.hex_cd.Def_QMAPerfectCompleteness_Proof_VariableHistoryEquality
import Definitions.hex_bb.hex_c9.Def_QMAPerfectCompleteness_Proof_VerifierAnalysis
import Theorems.hex_14.hex_b4.Thm_QMAPerfectCompleteness_Main_BlockProof_exact_block_identity
import Theorems.hex_e7.hex_a5.Thm_QMAPerfectCompleteness_Main_valid_certificate
import Theorems.hex_c9.hex_79.Thm_QMAPerfectCompleteness_Main_cyclic_constraint
import Theorems.hex_8c.hex_35.Thm_QMAPerfectCompleteness_Main_CyclicVerifier_acceptanceOperator

/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.Certificate
end QMAPerfectCompleteness.Main.Certificate
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof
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

/- Inline helpers retained from Solutions.EuclideanStates. -/
section


open Matrix
open scoped ComplexOrder MatrixOrder

namespace QMAPerfectCompleteness.Main.VerifierAnalysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma euclidNorm_nonneg (v : ι → ℂ) : 0 ≤ euclidNorm v := Real.sqrt_nonneg _

lemma euclidNorm_sq (v : ι → ℂ) : euclidNorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma euclidNorm_smul (c : ℂ) (v : ι → ℂ) :
    euclidNorm (c • v) = ‖c‖ * euclidNorm v := by
  simp only [euclidNorm, Pi.smul_apply, norm_smul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma euclidNorm_eq_zero_iff (v : ι → ℂ) : euclidNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hs : ∑ i, ‖v i‖ ^ 2 = 0 := by rw [← euclidNorm_sq, h]; norm_num
    funext i
    have hi : ‖v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs i (Finset.mem_univ i)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v i)])
  · rintro rfl
    simp [euclidNorm]

lemma euclidNorm_pos (v : ι → ℂ) (hv : v ≠ 0) : 0 < euclidNorm v := by
  exact lt_of_le_of_ne (euclidNorm_nonneg v) (Ne.symm (mt (euclidNorm_eq_zero_iff v).mp hv))



lemma normalize_euclidNorm (v : ι → ℂ) (hv : v ≠ 0) : euclidNorm (normalize v) = 1 := by
  rw [normalize, euclidNorm_smul]
  simp [norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (euclidNorm_nonneg v), ne_of_gt (euclidNorm_pos v hv)]

lemma normalize_kernel (B : Matrix κ ι ℂ) (v : ι → ℂ) (h : B *ᵥ v = 0) :
    B *ᵥ normalize v = 0 := by
  simp [normalize, Matrix.mulVec_smul, h]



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







end QMAPerfectCompleteness.Main.VerifierAnalysis

end

/- Inline helpers retained from Solutions.PointwiseSetup. -/
section


/-!
# Pointwise main-proof lemmas, following §3 of the paper

The certificate, cyclic constraint, and algebraic block identity are proved locally.
Pointwise lemmas are separate from class assembly and contain no proof holes.
Keep platform sources in Definitions/ and Theorems/ verbatim; do proof work in Solutions/.
-/

open Matrix

namespace QMAPerfectCompleteness.Main.ProofSetup





/-- Lemmas 3.7 and 3.4(i): the honest certificate closes the unnormalized history cycle. -/
theorem honest_history (V : Verifier gatesG2) (hyes : V.AcceptsSomeProof (2 / 3)) :
    ∃ (z : V.Proof) (a b : ℕ), IsValidCertificate V a b ∧
      V.historyVector z ≠ 0 ∧
      (1 - V.cyclicOp z ((a : ℝ) / b)) *ᵥ V.historyVector z = 0 := by
  obtain ⟨z, a, b, hvalid, hratio, hgamma⟩ := QMAPerfectCompleteness.Main.valid_certificate V hyes
  obtain ⟨hne, hkernel⟩ := (QMAPerfectCompleteness.Main.cyclic_constraint V).1 hyes z _ hgamma hratio
  exact ⟨z, a, b, hvalid, hne, hkernel⟩

/-- Lemma 3.6 converts any kernel vector into zero rejection amplitude. -/
theorem rejectionBlock_mulVec_eq_zero (V : Verifier gatesG2) (z : V.Proof)
    (a b : ℕ) (hvalid : IsValidCertificate V a b) (ψ : History V → ℂ)
    (hkernel : (1 - V.cyclicOp z ((a : ℝ) / b)) *ᵥ ψ = 0) :
    rejectionBlock V z a b *ᵥ ψ = 0 := by
  rw [rejectionBlock, BlockProof.exact_block_identity V z a b hvalid, Matrix.smul_mulVec, hkernel]
  simp

/-- The completeness part of the final proof, at the amplitude level. Normalization and the
conversion to a trace-one density matrix are proved in `VerifierAnalysis`. -/
theorem honest_zero_rejection (V : Verifier gatesG2)
    (hyes : V.AcceptsSomeProof (2 / 3)) :
    ∃ (z : V.Proof) (a b : ℕ), IsValidCertificate V a b ∧
      V.historyVector z ≠ 0 ∧ rejectionBlock V z a b *ᵥ V.historyVector z = 0 := by
  obtain ⟨z, a, b, hvalid, hne, hkernel⟩ := honest_history V hyes
  exact ⟨z, a, b, hvalid, hne,
    rejectionBlock_mulVec_eq_zero V z a b hvalid _ hkernel⟩











end QMAPerfectCompleteness.Main.ProofSetup

end

/- Inline helpers retained from Solutions.CertificateMixture. -/
section


open Matrix
open scoped ComplexOrder

namespace QMAPerfectCompleteness.Main.CertificateMixture
open VerifierAnalysis

variable {ι C : Type*} [Fintype ι] [Fintype C] [DecidableEq ι] [DecidableEq C]

lemma blockDiagonal_mulVec (E : C → Matrix ι ι ℂ) (ψ : ι × C → ℂ) (i : ι) (c : C) :
    (Matrix.blockDiagonal E *ᵥ ψ) (i, c) = (E c *ᵥ fun j => ψ (j, c)) i := by
  simp [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]





















lemma attachClaim_norm (c : C) (ψ : ι → ℂ) : euclidNorm (attachClaim c ψ) = euclidNorm ψ := by
  unfold euclidNorm attachClaim
  simp [Fintype.sum_prod_type, apply_ite]

lemma attachClaim_kernel (E : C → Matrix ι ι ℂ) (c : C) (ψ : ι → ℂ)
    (hker : E c *ᵥ ψ = 0) : Matrix.blockDiagonal E *ᵥ attachClaim c ψ = 0 := by
  ext ⟨i, d⟩
  rw [blockDiagonal_mulVec]
  by_cases h : d = c
  · subst d
    simpa [attachClaim] using congrFun hker i
  · simp [attachClaim, h, Matrix.mulVec, dotProduct]

/-- On a YES instance the full certificate/history rejection effect has a trace-one PSD
witness with expectation exactly zero. This is the semantic completeness of the construction;
the polynomial-time circuit realizing this effect is a separate remaining obligation. -/
theorem honest_full_state (V : Verifier gatesG2) (hyes : V.AcceptsSomeProof (2 / 3)) :
    ∃ ρ : Matrix (History V × Claim V) (History V × Claim V) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ (Matrix.blockDiagonal (claimRejection V) * ρ).trace.re = 0 := by
  classical
  obtain ⟨z, a, b, hv, hne, hzero⟩ := ProofSetup.honest_zero_rejection V hyes
  let c : Claim V := (z, ⟨a, hv.2.2.1⟩, ⟨b, hv.2.2.2.1⟩)
  let ψ := normalize (V.historyVector z)
  have hψ : euclidNorm ψ = 1 := normalize_euclidNorm _ hne
  have hblock : ProofSetup.rejectionBlock V z a b *ᵥ ψ = 0 := normalize_kernel _ _ hzero
  have hclaim : claimRejection V c *ᵥ ψ = 0 := by
    dsimp [claimRejection, c]
    rw [if_pos hv, ← Matrix.mulVec_mulVec, hblock, Matrix.mulVec_zero]
  let Ψ := attachClaim c ψ
  have hnorm : euclidNorm Ψ = 1 := (attachClaim_norm c ψ).trans hψ
  refine ⟨pureDensity Ψ, pureDensity_posSemidef _, pureDensity_trace_one _ hnorm, ?_⟩
  rw [pureDensity_expectation, attachClaim_kernel _ _ _ hclaim]
  simp

end QMAPerfectCompleteness.Main.CertificateMixture

end

/- Inline helpers retained from Solutions.CoherentCertificate. -/
section


/-! Coherent certificate control, invalid-claim rejection, and the final acceptance bridge.
This module proves the measurement algebra independently of how the literal dynamic
comparison circuit is synthesized. -/
open Matrix
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
namespace QMAPerfectCompleteness.Main.CoherentCertificate
open CertificateMixture VerifierAnalysis
















lemma trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℂ) : (A.submatrix e e).trace = A.trace :=
  e.sum_comp (fun i => A i i)

lemma trace_product_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix κ κ ℂ) :
    (A.submatrix e e * B.submatrix e e).trace = (A*B).trace := by
  rw [Matrix.submatrix_mul_equiv]
  exact trace_reindex e _

/-- Any literal verifier with the exact analysed acceptance operator has perfect completeness.
The equivalence explicitly accounts for the physical ordering of certificate/history wires. -/
theorem acceptsSome_of_effect {G : GateSet} (V : Verifier gatesG2) (W : Verifier G)
    (e : W.Proof ≃ ProofReg V)
    (hE : W.acceptanceOperator =
      (1 - Matrix.blockDiagonal (claimRejection V)).submatrix e e)
    (hyes : V.AcceptsSomeProof (2/3)) : W.AcceptsSomeProof 1 := by
  obtain ⟨ρ,hρ,ht,hzero⟩ := honest_full_state V hyes
  refine ⟨ρ.submatrix e e,⟨hρ.submatrix _,(trace_reindex e ρ).trans ht⟩,?_⟩
  change (1 : ℝ) ≤ (W.acceptanceOperator * ρ.submatrix e e).trace.re
  rw [hE,trace_product_reindex,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,ht]
  simp only [Complex.sub_re,Complex.one_re,hzero,sub_zero,le_refl]



end QMAPerfectCompleteness.Main.CoherentCertificate

end



/-! The complete literal coherent-certificate verifier. It initializes η, computes the
certificate-dependent arithmetic and validity, executes the exact dynamic block circuit,
and sets one physical accepting output iff the certificate is valid and Z is nonzero. -/
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace QMAPerfectCompleteness.Main.CyclicVerifier
end QMAPerfectCompleteness.Main.CyclicVerifier
section
open QMAPerfectCompleteness QMAPerfectCompleteness.Main QMAPerfectCompleteness.Main.CyclicVerifier
open BlockCircuit CertificateCoordinates CertificateMasterLayout CertificateVerifierLayout
open CoherentCertificate CertificatePreparation






























/-- Honest certificates/history give acceptance exactly one in the literal physical verifier. -/
theorem solution (V : Verifier gatesG2) (hyes : V.AcceptsSomeProof (2/3)) :
    (compileVerifier V).AcceptsSomeProof 1 :=
  acceptsSome_of_effect V (compileVerifier V) (proofEquiv V) (acceptanceOperator V) hyes
