-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelativeIndexFlags.unipotent_conj_index_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:51:08.840542+00:00
-- url     : https://prove2.me/submissions/6343736b-04a8-4000-80d4-6cfd22c30524

import Mathlib
import Definitions.hex_fd.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_Development
import Definitions.hex_40.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_RelIndexUnipotentConjSymm
import Definitions.hex_8b.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_UnipotentConjIndexHolds
import Theorems.hex_b8.hex_a6.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_Filt_closure_le_FG
import Theorems.hex_3c.hex_32.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_Filt_relIndex_unipotent_conj_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
namespace Formalism.L2.SG.Pf.RelativeIndexFlags
theorem _root_.solution (n : ℕ) (K : Type*) [Field K] : UniConjIdx n K := by
  intro X g hg hX _ _
  exact Filt.relIndex_unipotent_conj_symm (loGen n K) Filt.closure_le_FG X g hg hX
end Formalism.L2.SG.Pf.RelativeIndexFlags
