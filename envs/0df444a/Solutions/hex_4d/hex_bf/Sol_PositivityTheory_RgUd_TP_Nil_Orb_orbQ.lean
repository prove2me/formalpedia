-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.orbQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:40:35.913752+00:00
-- url     : https://prove2.me/submissions/1e6dd4a7-c705-443c-a1ee-6ac52a559dc9

import Definitions.hex_e1.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_HomomorphismContinuity_T2SpaceLocalField
import Definitions.hex_ca.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_OrbQ
import Theorems.hex_51.hex_c9.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Asm_orbQ_of
import Theorems.hex_13.hex_ea.Thm_PositivityTheory_RgUd_TP_Nil_Orb_modBound0
import Theorems.hex_68.hex_45.Thm_PositivityTheory_RgUd_TP_Nil_Orb_reps0
import Theorems.hex_61.hex_2e.Thm_PositivityTheory_RgUd_TP_Nil_Orb_stepH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Nil.Orb
theorem _root_.solution : PositivityTheory.RgUd.TP.Nil.OrbQ k := Asm.orbQ_of k (reps0 k) (stepH k) (modBound0 k)
end PositivityTheory.RgUd.TP.Nil.Orb
