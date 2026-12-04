-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocCP.locPsiContC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:59:25.062868+00:00
-- url     : https://prove2.me/submissions/6a6c79b0-c102-4946-acec-fdd31c5bbf18

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreMore
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Theorems.hex_b4.hex_48.Thm_Formalism_L2_SG_Pf_LocCP_psiE_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocCP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel MeasureTheory Topology
attribute [local instance] factRes
variable {D : D7} (p : PlF D)
namespace Formalism.L2.SG.Pf.LocCP
theorem _root_.solution : LocPsiContC := fun _ _ p => psiE_cont p
end Formalism.L2.SG.Pf.LocCP
