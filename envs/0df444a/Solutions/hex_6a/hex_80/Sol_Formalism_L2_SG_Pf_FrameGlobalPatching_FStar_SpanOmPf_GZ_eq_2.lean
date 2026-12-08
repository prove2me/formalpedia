-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.SpanOmPf.GZ_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:36:59.162051+00:00
-- url     : https://prove2.me/submissions/331da9ee-1ba7-4f4c-8327-673ad5388393

import Mathlib
import Definitions.hex_81.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsotropicSpanOrthogonalAnisotropicVector
import Definitions.hex_b8.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_OmegaHermitianZ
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.SpanOmPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} (F : FlagG (VS D) D.R.rS T) (F' : FlagG (VS D) D.R.rS T')
theorem solution : GZ F.fvec F'.fvec = Zhat F F' := by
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
  | (try unfold F.fvec; try unfold F'.fvec; try unfold Zhat; first | rfl | ring | abel | norm_num | simp_all | grind)
