-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.uniA_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:31.692152+00:00
-- url     : https://prove2.me/submissions/13f0dafa-39b3-4dce-be9a-4e1619cc79a5

import Mathlib
import Definitions.hex_b2.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicBase
import Definitions.hex_04.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
import Definitions.hex_80.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UniAMulDiag
import Definitions.hex_59.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAUni

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryDimensionFormula
open Matrix
variable {F : Type} [Field F] {k : ℕ}
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (x : GL (Fin k) F) (hx : ∀ i j : Fin k, j < i → (x : Matrix (Fin k) (Fin k) F) i j = 0) :
    (x : Matrix (Fin k) (Fin k) F).BlockTriangular id := fun i j h => hx i j h
end PI.UnitaryDimensionFormula
