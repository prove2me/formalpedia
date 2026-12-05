-- Prove2me | solution 1 for GlobalTheory.NormSum.Term.Bd.prod_coe
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:29:48.545016+00:00
-- url     : https://prove2.me/submissions/068a519c-e212-4bf5-828d-a9f563eb8350

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslatesStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_NormSum_Term_Bd_coe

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
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
theorem solution {n : ℕ} {A : ℝ} (c : Fin n → Qbar) (h : ∀ i, ‖lam (c i)‖ ≤ A) :
    Bd lam (A ^ n) (∏ i, (c i : ℂ)) := by
  have := Bd.coe (lam := lam) (B := A ^ n) (x := ∏ i, c i) (by
    rw [map_prod, norm_prod]
    calc ∏ i, ‖lam (c i)‖ ≤ ∏ _i : Fin n, A :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => h i)
      _ = A ^ n := by simp)
  simpa using this
