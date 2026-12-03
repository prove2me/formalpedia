-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_q_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:34.39133+00:00
-- url     : https://prove2.me/submissions/cebc0c25-59ac-4e12-89d1-9db043d42431

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (p : PlF D) (g : Loc.SplitG (Z.M p).L) : (g.q : (D.s.atP p).Fp) ≠ 0 :=
  fun h => g.q_irr.ne_zero (Subtype.ext h)
end Formalism.L2.SG.Pf.BBTie
