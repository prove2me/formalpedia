-- Prove2me | solution 1 for GlobalTheory.PMon.FLOne.kd_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:53:45.03188+00:00
-- url     : https://prove2.me/submissions/714560a2-9d95-4e8c-86a0-36715a8d5059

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
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
namespace GlobalTheory.PMon.FLOne
theorem _root_.solution {κ : ↥(MaximalUnramifiedExtension l)} (hκ : κ ≠ 0) : kd P κ * kd P κ⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
end GlobalTheory.PMon.FLOne
