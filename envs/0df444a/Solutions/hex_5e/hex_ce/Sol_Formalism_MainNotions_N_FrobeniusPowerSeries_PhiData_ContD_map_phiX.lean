-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_map_phiX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:45:22.548454+00:00
-- url     : https://prove2.me/submissions/60828d43-d930-4e08-9b0b-cc51dc98134c

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_1e.hex_fc.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_constantCoeff_residue_u_X_pow
import Theorems.hex_6d.hex_01.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierS_subst_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
omit hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution :
    (P.φ X).map (IsLocalRing.residue O) = (P.u * X ^ l).map (IsLocalRing.residue O) := by
  rw [P.hred, PowerSeries.map_X, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero P.constantCoeff_residue_u_X_pow)]
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
