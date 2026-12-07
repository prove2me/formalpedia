-- Prove2me | solution 2 for Formalism.L2.SG.GGMirabolic.Inhab.character_elementary_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:24.095628+00:00
-- url     : https://prove2.me/submissions/212c4455-7f3f-4315-be59-2afa182eed20

import Definitions.hex_ee.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolic
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GGMirabolic Formalism.L2.SG.GGMirabolic.Inhab
open Formalism.L2.SG.GGMirabolic
noncomputable section
open Classical
theorem solution : psiU psi3 u12 = psi3 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
