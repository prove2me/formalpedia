-- Prove2me | solution 1 for Formalism.REAL.signedCasimir_quotient_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T13:35:09.446131+00:00
-- url     : https://prove2.me/submissions/2b26e48f-5828-464e-9ef2-2bea097339af

import Definitions.hex_d9.hex_19.Def_Formalism_RealPlaceAnalysis_SmoothVectorGrowthBound
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_d7.hex_69.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CasComm
import Definitions.hex_6e.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SmoothOnGroupSum
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Theorems.hex_b7.hex_e1.Thm_Formalism_REAL_lie_operator_quotient_mk
import Theorems.hex_16.hex_09.Thm_Formalism_REAL_finset_sum_quotient_mk
import Theorems.hex_99.hex_cb.Thm_Formalism_REAL_coe_finset_sum_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ENNReal
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.REAL
theorem _root_.solution (u : smoothFunctionsOnGroup ε) :
    signedCasimirQuotient ε (quotientMkAlt u) = quotientMkAlt ⟨signedCasimirDifference ε u, smooth_signedCasimir (smoothFunctions_smooth u)⟩ := by
  unfold signedCasimirQuotient
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    lie_operator_quotient_mk, ← quotient_mk_smul, finset_sum_quotient_mk]
  rw [quotient_mk_eq_iff]
  intro g _
  simp only [coe_finset_sum_smooth, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl
end Formalism.REAL
