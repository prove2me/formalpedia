-- Prove2me | solution 1 for GlobalTheory.PMon.FLOne.mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:22:12.832681+00:00
-- url     : https://prove2.me/submissions/00fe267f-8e25-4e27-b297-b285abb7f4ca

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
import Theorems.hex_94.hex_d6.Thm_GlobalTheory_PMon_Fil_sum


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
theorem _root_.solution (A B : Matrix n n P.R.BdR) (hA : ∀ i j, A i j ∈ Fil P 0) (hB : ∀ i j, B i j ∈ Fil P 0) (i j : n) :
    (A * B) i j ∈ Fil P 0 := by
  rw [Matrix.mul_apply]
  exact Fil_sum fun k _ => Fil_mul_left (hA i k) (hB k j)
end GlobalTheory.PMon.FLOne
