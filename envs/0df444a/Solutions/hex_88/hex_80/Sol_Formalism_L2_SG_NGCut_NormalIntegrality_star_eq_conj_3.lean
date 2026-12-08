-- Prove2me | solution 3 for Formalism.L2.SG.NGCut.NormalIntegrality.star_eq_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:16:46.949511+00:00
-- url     : https://prove2.me/submissions/7bbd4517-fc81-4803-81b3-394048f9fd56

import Mathlib
import Definitions.hex_d7.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CardMulConjEqLeOfFractionalIdeal
import Definitions.hex_ee.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCOfOcc
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_da.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormalIntegrality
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
theorem solution (x : D.host.E) : star x = IsCMField.complexConj D.host.E x := by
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
  | (try unfold star; try unfold IsCMField.complexConj; try unfold D.host.E; first | rfl | ring | abel | norm_num | simp_all | grind)
