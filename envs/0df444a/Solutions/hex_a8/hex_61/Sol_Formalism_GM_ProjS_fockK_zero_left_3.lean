-- Prove2me | solution 3 for Formalism.GM.ProjS.fockK_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:53:16.108187+00:00
-- url     : https://prove2.me/submissions/90bdbe3e-2722-4635-845a-64dd7c84b726

import Definitions.hex_08.hex_5e.Def_Formalism_MahlerMeasure_TieVars
import Definitions.hex_df.hex_bf.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LevelAct
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.ProjS
open MvPolynomial Finset
variable {k σ : Type} [Field k]
theorem solution (G : MvPolynomial σ k) : M.fockK 0 G = 0 := by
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
  | (try unfold M.fockK; first | rfl | ring | abel | norm_num | simp_all | grind)
