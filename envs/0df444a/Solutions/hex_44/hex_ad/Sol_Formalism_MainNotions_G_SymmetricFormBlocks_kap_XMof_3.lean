-- Prove2me | solution 3 for Formalism.MainNotions.G.SymmetricFormBlocks.kap_XMof
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:46.262487+00:00
-- url     : https://prove2.me/submissions/94ab3c16-c1d5-43a5-8966-0f60b718fc7e

import Definitions.hex_56.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DimYOvr
import Definitions.hex_3b.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExponentMatrixFirstDepthEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
theorem solution (dl : DCl X) (a : Fin X.s → ℕ) (b : SegBlock X.s X.r) (x : Lv C0 CE1 CE2 X) :
    (XMof C0 CE1 CE2 X dl a b x).κ = kapS X := by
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
  | (try unfold XMof; try unfold CE1; try unfold CE2; first | rfl | omega | ring | norm_num | simp_all | grind)
