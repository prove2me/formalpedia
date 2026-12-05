-- Prove2me | solution 1 for GlobalTheory.NormSum.Term.minorZ_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:04.785937+00:00
-- url     : https://prove2.me/submissions/ff39d7d3-3ee9-4592-8cfd-466711b0d051

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslatesStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Theorems.hex_38.hex_69.Thm_GlobalTheory_NormSum_Term_Bd_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Term
theorem solution (D : D7) {a d : ℕ} {n : D.what₂.Tau → ℕ} (T : Tup D a d n) :
    (minorZ D T).IsHomogeneous (a * ∑ τ, n τ) := by
  have h : a * ∑ τ, n τ = ∑ τ, ∑ _j : Fin (n τ), a := by
    simp [Finset.mul_sum, mul_comm]
  rw [h]
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun τ _ => MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => ?_
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have h2 := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin a))
    (fun i => (MvPolynomial.X (τ, (T τ j).1 (σ i), i) : MvPolynomial (GL3Theta.Idx D a d) ℤ)) (fun _ => 1)
    (fun i _ => MvPolynomial.isHomogeneous_X _ _)
  have h3 := (MvPolynomial.isHomogeneous_C (GL3Theta.Idx D a d) ((Equiv.Perm.sign σ : ℤˣ) : ℤ)).mul h2
  simpa using h3
