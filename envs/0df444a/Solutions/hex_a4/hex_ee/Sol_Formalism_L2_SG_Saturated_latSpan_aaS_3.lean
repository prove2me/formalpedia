-- Prove2me | solution 3 for Formalism.L2.SG.Saturated.latSpan_aaS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:11:44.783628+00:00
-- url     : https://prove2.me/submissions/df0fe489-3e4d-4171-a479-6c40d6f34bed

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem solution {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) : latSpan (aaS D) F0.e = XS D F0 := by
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
  | (try unfold latSpan; try unfold aaS; try unfold F0.e; first | rfl | ring | abel | norm_num | simp_all | grind)
