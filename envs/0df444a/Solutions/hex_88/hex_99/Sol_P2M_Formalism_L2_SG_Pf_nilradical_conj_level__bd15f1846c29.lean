-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_nilradical_conj_level__bd15f1846c29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:00:53.579174+00:00
-- url     : https://prove2.me/submissions/eb6b67f8-8b50-4152-a5a5-1dc55d6a4458

import Mathlib
import Definitions.hex_76.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNHomPf
import Definitions.hex_eb.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_VanishNConj
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_3e.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiTrivOut
import Theorems.hex_18.hex_ab.Thm_Formalism_L2_SG_Pf_nilradical_conj_level_of_mem
import Theorems.hex_e0.hex_d9.Thm_Formalism_L2_SG_Pf_unipotent_in_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.TermOp.Vanish
namespace Formalism.L2.SG.Pf
theorem _root_.solution : NilradicalConjLevel :=
  nilradical_conj_level_of_mem fun _ X u => unipotent_in_level X u
end Formalism.L2.SG.Pf
