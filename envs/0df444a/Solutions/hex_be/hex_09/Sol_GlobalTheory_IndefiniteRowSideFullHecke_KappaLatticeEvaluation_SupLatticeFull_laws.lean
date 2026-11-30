-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation.SupLatticeFull.laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:33:55.882464+00:00
-- url     : https://prove2.me/submissions/a3b0b648-5b3e-42fe-812f-2cc61dd78478

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_62.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_KappaLatticeEvaluation
import Theorems.hex_38.hex_59.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KappaLatticeEvaluation_Pinned_of_laws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
namespace SupLatticeFull
theorem _root_.solution (h : SupLatticeFull) : SupLatticeFullLaws := fun D T hL => h D T (Pinned.of_laws hL)
end SupLatticeFull
end GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
