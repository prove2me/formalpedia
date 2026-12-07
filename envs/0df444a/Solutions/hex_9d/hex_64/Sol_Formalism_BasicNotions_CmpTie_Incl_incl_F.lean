-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.Incl.incl_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:55:44.2392+00:00
-- url     : https://prove2.me/submissions/6a661f05-ebfd-4812-865e-2c22ca73ddb8

import Definitions.hex_d6.hex_21.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_InclAsm
import Definitions.hex_f5.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafMain
import Definitions.hex_48.hex_32.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_InclDone
import Theorems.hex_15.hex_4e.Thm_Formalism_BasicNotions_CmpTie_Incl_comparison_toBdRPlus
import Theorems.hex_75.hex_df.Thm_Formalism_BasicNotions_CmpTie_Incl_incl_native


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
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.BasicNotions.CmpTie.Incl
theorem _root_.solution (f : Reformulated.AutPerF.Bcris l (Cmp6.OC l) →+* Reformulated.AutPerF.BdR l (Cmp6.OC l)) :
    IsCrisDRF f ↔ Formalism.Per6.IsCrisDR l (((Cmp6.cD l).toRingHom.comp f).comp (Cmp6.cBc l).symm.toRingHom) :=
  incl_native l (comparison_toBdRPlus l) f
end Formalism.BasicNotions.CmpTie.Incl
