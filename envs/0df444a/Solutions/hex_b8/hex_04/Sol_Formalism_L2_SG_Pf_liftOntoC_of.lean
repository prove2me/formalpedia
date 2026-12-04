-- Prove2me | solution 1 for Formalism.L2.SG.Pf.liftOntoC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:43:42.585826+00:00
-- url     : https://prove2.me/submissions/dba540f2-4441-4077-9f6d-a9c6e7bbfc23

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_24.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LiftOntoCOf
import Theorems.hex_17.hex_81.Thm_Formalism_L2_SG_Pf_Act_liftOnto
import Theorems.hex_e8.hex_f8.Thm_Formalism_L2_SG_Pf_ratPt_holds
import Theorems.hex_c3.hex_f5.Thm_Formalism_L2_SG_Pf_toTermRel_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hLI : ∀ D : Formalism.BasicNotions.D7, Formalism.L2.SG.TermTieOf.LatIso D) : Formalism.L2.SG.Pf.SatGram.LiftOntoC :=
  fun D X Y u u' => Act.liftOnto (hLI D) (ratPt_holds D X) Y u u' (toTermRel_holds X u u' _ _)
end Formalism.L2.SG.Pf
