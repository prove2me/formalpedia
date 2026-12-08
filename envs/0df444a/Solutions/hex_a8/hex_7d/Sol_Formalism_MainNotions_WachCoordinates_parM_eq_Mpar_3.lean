-- Prove2me | solution 3 for Formalism.MainNotions.WachCoordinates.parM_eq_Mpar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:34:17.131405+00:00
-- url     : https://prove2.me/submissions/f85ce8f3-549e-45ba-b532-f616eb06f19d

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
theorem solution (l g h : ℕ) : Formalism.ExponentWindows.E.parM l h g = Mpar l g h := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Formalism.ExponentWindows.E.parM; try unfold Mpar; first | rfl | omega | ring | norm_num | simp_all | grind)
