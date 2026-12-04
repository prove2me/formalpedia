-- Prove2me | solution 1 for GlobalTheory.UnipRadUnit.radCond_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:18.539387+00:00
-- url     : https://prove2.me/submissions/c0244c52-e098-4916-bbf1-21d5007d4747

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpace
import Theorems.hex_bf.hex_22.Thm_P2M_GlobalTheory_UnipRadUnit_vecMulVec_mulVec__d8ebaaa74ae8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.UnipRadUnit
variable {n : ℕ}
namespace GlobalTheory.UnipRadUnit
theorem _root_.solution {ε : Fin n → Bool} {e : Fin n → ℂ} (hfe : star e ⬝ᵥ (Jm ε *ᵥ e) = 0)
    (φ : Fin n → ℂ) (hφ : φ ⬝ᵥ e = 0) : RadCond ε e (vecMulVec e φ) := by
  refine ⟨by rw [vecMulVec_mulVec', hφ, zero_smul], fun y _ => ⟨φ ⬝ᵥ y, vecMulVec_mulVec' _ _ _⟩,
    fun y => ?_⟩
  rw [vecMulVec_mulVec', mulVec_smul, dotProduct_smul, hfe, smul_zero]
end GlobalTheory.UnipRadUnit
