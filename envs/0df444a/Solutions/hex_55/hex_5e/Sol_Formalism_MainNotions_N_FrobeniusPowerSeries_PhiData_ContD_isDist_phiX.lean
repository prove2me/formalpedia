-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_isDist_phiX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:00:21.108506+00:00
-- url     : https://prove2.me/submissions/56913852-8b30-4a25-8e17-c67c87158454

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_f4.hex_90.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_a_ne
import Theorems.hex_5e.hex_ce.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_map_phiX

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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution : IsDist (P.φ X) := by
  show (P.φ X).map (IsLocalRing.residue O) ≠ 0
  rw [P.ContD_map_phiX]
  exact P.ContD_a_ne
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
