-- Prove2me | solution 1 for QEC.Distillation.BK05T.fiveQubitAcceptedOutput_toOperator
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:23:22.707494+00:00
-- url     : https://prove2.me/submissions/f9ae91ea-4f6e-4497-8e5d-d8c670f8e8cc

import Definitions.hex_a3.hex_b2.Def_QECert_BK05T_AcceptedOutput
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open QEC.Semantics QEC.Semantics.Qubit
open QEC.Distillation.OneQubitMagic
open QEC.Distillation.BK05T.QECertAcceptedOutput
open scoped BigOperators ComplexOrder TensorProduct


theorem solution (epsilon : Real) (hzero : 0 ≤ epsilon) (hone : epsilon ≤ 1) :
    (fiveQubitAcceptedOutput epsilon hzero hone).toOperator =
      ((fiveQubitRawTOneCoefficient epsilon /
          fiveQubitSuccessProbability epsilon : Real) : Complex) •
        tZero.toOperator +
      ((fiveQubitRawTZeroCoefficient epsilon /
          fiveQubitSuccessProbability epsilon : Real) : Complex) •
        tOne.toOperator := by
  rw [fiveQubitAcceptedOutput,
    DensityOperator.convexCombination_toOperator]
  simp [DensityOperator.convexCombinationOperator,
    fiveQubitAcceptedOutputWeight, tInputComponent]
  simp only [RCLike.real_smul_eq_coe_smul (K := Complex)]
  norm_num
