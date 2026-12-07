-- Prove2me | solution 1 for GlobalTheory.PMon.FLOne.unitM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:55:30.596991+00:00
-- url     : https://prove2.me/submissions/a7e7c513-e613-4b92-bd08-011740b9faf8

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_b3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantEqUnramifiedMulPeriodStatement
import Definitions.hex_05.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentFrobSolutionsCrisProofStatement
import Definitions.hex_77.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecondKindMatrixMooreDetNeZeroStatement
import Definitions.hex_18.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZeroStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_82.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeDegreeOne
import Theorems.hex_5c.hex_1e.Thm_GlobalTheory_PMon_FLOne_adj_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FLOne
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.PMon.FLOne
theorem _root_.solution (M : Matrix n n P.R.BdR) (hM : ∀ i j, M i j ∈ Fil P 0) (y : P.R.BdR) (hy : y ∈ Fil P 0)
    (h : M.det * y = 1) : ∃ W : GL n P.R.BdR, (W : Matrix n n P.R.BdR) = M ∧ UnitM P W := by
  have hu : IsUnit M.det := (Units.mkOfMulEqOne _ _ h).isUnit
  refine ⟨Matrix.nonsingInvUnit M hu, rfl, hM, fun i j => ?_⟩
  change (M⁻¹ : Matrix n n P.R.BdR) i j ∈ Fil P 0
  have hi : Ring.inverse M.det = y := by
    rw [← mul_one (Ring.inverse _), ← h, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [Matrix.inv_def, hi, Matrix.smul_apply, smul_eq_mul]
  exact Fil_mul_left hy (adj_mem M hM i j)
end GlobalTheory.PMon.FLOne
