-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.Incl.incl_native
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:53:34.736778+00:00
-- url     : https://prove2.me/submissions/fbb6b1ab-0595-4eac-94ba-a36597a1578e

import Definitions.hex_a7.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Bridge
import Definitions.hex_99.hex_6a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IsCrisDRAToBdRPlusIff
import Definitions.hex_1d.hex_c6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IsCrisDRAIff
import Definitions.hex_e6.hex_f4.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_Assembly
import Definitions.hex_d6.hex_21.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_InclAsm
import Theorems.hex_67.hex_75.Thm_Cmp6_cBc_algebraMap
import Theorems.hex_fd.hex_0f.Thm_Cmp6_cD_algebraMap
import Theorems.hex_9f.hex_39.Thm_Formalism_BasicNotions_CmpTie_Incl_isCrisDRA_iff
import Theorems.hex_df.hex_fb.Thm_Formalism_BasicNotions_CmpTie_Incl_isCrisDRA_toBdRPlus_iff
import Theorems.hex_17.hex_5c.Thm_Formalism_BasicNotions_CmpTie_Incl_isCrisDRF_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.BasicNotions.CmpTie.Incl
theorem _root_.solution
    (hι : ∀ x : Reformulated.AutPerF.Acris l (Cmp6.OC l),
      Cmp6.cP l (Reformulated.AutPerF.Acris.toBdRPlus l (Cmp6.OC l) x) = ACris.iota ℂ_[l] l (Cmp6.cA l x))
    (f : Reformulated.AutPerF.Bcris l (Cmp6.OC l) →+* Reformulated.AutPerF.BdR l (Cmp6.OC l)) :
    IsCrisDRF f ↔ Formalism.Per6.IsCrisDR l (((Cmp6.cD l).toRingHom.comp f).comp (Cmp6.cBc l).symm.toRingHom) := by
  rw [isCrisDRF_iff, ← isCrisDRA_toBdRPlus_iff]
  exact isCrisDRA_iff (Cmp6.cA l) (Cmp6.cBc l) (Cmp6.cP l) (Cmp6.cD l) (Reformulated.AutPerF.Acris.toBdRPlus l (Cmp6.OC l))
    (fun x => Cmp6.cBc_algebraMap l x) (fun y => Cmp6.cD_algebraMap l y) hι f
end Formalism.BasicNotions.CmpTie.Incl
