-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.Final.orbP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:07:49.042048+00:00
-- url     : https://prove2.me/submissions/96cd7885-4f49-47db-ad47-6d02d04f839e

import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
import Definitions.hex_fa.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_IdempotentFibres_TraceNeZeroOfIdem
import Definitions.hex_24.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CentralizerRepresentatives_ImportsAlt
import Definitions.hex_96.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_NabsPow
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
import Definitions.hex_87.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_StepModPf
import Definitions.hex_23.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_OrbP
import Theorems.hex_ff.hex_50.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_modBound
import Theorems.hex_ff.hex_9f.Thm_PositivityTheory_RgUd_T_Nil_Orb_BReps_reps
import Theorems.hex_aa.hex_db.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_stepMod_pf
import Theorems.hex_3d.hex_a1.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_orbP_of
import Theorems.hex_e3.hex_eb.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ofib_fibZN
import Theorems.hex_b5.hex_46.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_zNClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Nil.Orb.Final
theorem _root_.solution [CharZero k] : OrbP (k := k) :=
  Oasm.orbP_of k (Ozn.zNClosed (k := k)) (Ofib.fibZN (k := k)) (BReps.reps k) (BStep.stepMod_pf k) (BModbound.modBound k)
end PositivityTheory.RgUd.T.Nil.Orb.Final
