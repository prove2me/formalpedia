-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.Incl.zt3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:49:34.87296+00:00
-- url     : https://prove2.me/submissions/4dedce4b-bce9-47b8-9c0a-e313e4a3806a

import Definitions.hex_9b.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafDefs
import Definitions.hex_12.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Zt3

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
set_option maxHeartbeats 200000
namespace Formalism.BasicNotions.CmpTie.Incl
theorem _root_.solution (a : Reformulated.AutPerF.AcrisZero l (Cmp6.OC l)) :
    ((Reformulated.AutPerF.AcrisZero.map l (Cmp6.e l).toRingHom a : Reformulated.AutPerF.AcrisZero l (NC l)) : Reformulated.AutPerF.AinfInv l (NC l)) =
      Reformulated.AutPerF.AinfInv.map l (Cmp6.e l).toRingHom (a : Reformulated.AutPerF.AinfInv l (Cmp6.OC l)) :=
  Reformulated.AutPerF.AcrisZero.coe_map _ _
end Formalism.BasicNotions.CmpTie.Incl
