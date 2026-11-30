-- Prove2me | solution 1 for Formalism.REAL.coe_finset_sum_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T13:16:27.117771+00:00
-- url     : https://prove2.me/submissions/2e5a7d02-f2b2-4400-8914-b478ba1296c9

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
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → smoothFunctionsOnGroup ε) (x : Matrix (Fin n) (Fin n) ℂ) :
    ((∑ i ∈ s, f i : smoothFunctionsOnGroup ε) : Matrix (Fin n) (Fin n) ℂ → ℂ) x =
      ∑ i ∈ s, (f i : Matrix (Fin n) (Fin n) ℂ → ℂ) x := by
  rw [Submodule.coe_sum, Finset.sum_apply]
end Formalism.REAL
