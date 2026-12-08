-- Prove2me | solution 3 for Formalism.L2.SG.GGMirabolic.Inhab.character_elementary_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:38.94112+00:00
-- url     : https://prove2.me/submissions/7d4540a8-3458-48cf-b97b-23a2ba63dae0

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold psiU; try unfold psi3; first | rfl | ring | abel | norm_num | simp_all | grind)
