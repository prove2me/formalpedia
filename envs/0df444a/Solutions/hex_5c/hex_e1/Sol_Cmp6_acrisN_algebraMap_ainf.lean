-- Prove2me | solution 1 for Cmp6.acrisN_algebraMap_ainf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:43.328143+00:00
-- url     : https://prove2.me/submissions/37022d1e-b7f5-4b2f-b1c4-b6d69074be2a

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Theorems.hex_38.hex_6c.Thm_Cmp6_acrisNHom_algebraMap
import Theorems.hex_1e.hex_6a.Thm_Cmp6_zeroEquiv_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (a : Reformulated.AutPerF.Ainf l (NC l)) :
    acrisN l (algebraMap (Reformulated.AutPerF.Ainf l (NC l)) (Reformulated.AutPerF.Acris l (NC l)) a) =
      algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l) a := by
  rw [IsScalarTower.algebraMap_apply (Reformulated.AutPerF.Ainf l (NC l)) (Reformulated.AutPerF.AcrisZero l (NC l))
    (Reformulated.AutPerF.Acris l (NC l))]
  change acrisNHom l _ = _
  rw [acrisNHom_algebraMap, zeroEquiv_algebraMap,
    IsScalarTower.algebraMap_apply (AInf ℂ_[l] l) (ACris.ACrisZero ℂ_[l] l) (ACris.ACris ℂ_[l] l)]
end Cmp6
