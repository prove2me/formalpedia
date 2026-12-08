-- Prove2me | solution 3 for Formalism.MainNotions.Inhab.duStarU_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:39:12.640784+00:00
-- url     : https://prove2.me/submissions/9d7b8ead-8342-48cb-8c39-d4641c1a8737

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
theorem solution (D : D7) (u : D.what₂.Word) : duStarU D u = duStarH D.host (D.hcW u) := by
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
  | (try unfold duStarU; try unfold duStarH; try unfold D.host; first | rfl | ring | abel | norm_num | simp_all | grind)
