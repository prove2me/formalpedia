-- Prove2me | solution 1 for GlobalTheory.LowIrr.rowOp_diag_monomial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:58:40.681638+00:00
-- url     : https://prove2.me/submissions/2123e0bd-13ca-4a3c-9dee-c91bc6ba10cc

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_Capelli_rowOp_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr
theorem solution {σ I J : Type*} [Fintype J] (z : I × J → σ) (c : I) (s : σ →₀ ℕ)
    (a : ℂ) : GlobalTheory.Capelli.rowOp ℂ z c c (monomial s a) =
      (((∑ k, s (z (c, k)) : ℕ) : ℤ) : ℂ) • monomial s a := by
  classical
  rw [GlobalTheory.Capelli.rowOp_apply]
  simp only [MvPolynomial.X_mul_pderiv_monomial]
  rw [← Finset.sum_smul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
