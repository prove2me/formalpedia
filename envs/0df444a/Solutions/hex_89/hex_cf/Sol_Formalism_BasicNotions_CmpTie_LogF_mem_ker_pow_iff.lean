-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.LogF.mem_ker_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:54:35.033825+00:00
-- url     : https://prove2.me/submissions/e05a1042-1586-4242-a703-73b5ccb1815f

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
import Definitions.hex_43.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_MemKerPowIff
import Theorems.hex_ba.hex_3d.Thm_Reformulated_AutPerF_Acris_ker_eval
import Theorems.hex_92.hex_87.Thm_Reformulated_AutPerF_BdRPlus_ker_eval
import Theorems.hex_42.hex_f5.Thm_Reformulated_AutPerF_BdRPlus_ker_thetaC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.LogF
open Reformulated.AutPerF
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.BasicNotions.CmpTie.LogF
theorem _root_.solution (x : B l) (n : ℕ) :
    x ∈ RingHom.ker (BdRPlus.thetaC l (PadicComplexInt l)) ^ n ↔ BdRPlus.eval l (Cmp6.OC l) n x = 0 := by
  rw [BdRPlus.ker_thetaC, ← RingHom.mem_ker, BdRPlus.ker_eval]
  rfl
end Formalism.BasicNotions.CmpTie.LogF
