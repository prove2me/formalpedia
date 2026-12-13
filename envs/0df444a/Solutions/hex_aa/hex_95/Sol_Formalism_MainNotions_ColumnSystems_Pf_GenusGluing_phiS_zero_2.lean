-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.phiS_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T14:36:49.289524+00:00
-- url     : https://prove2.me/submissions/03ee2de4-b524-4e0f-9756-1670199f5eb3

import Mathlib
import Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial
variable (X : Loc) (j : Fin (numSeg X.TT))
theorem solution [NeZero X.m] : phiS X j (0, Fin.castAdd X.m 0) = ((topStart X j, true), 0) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold phiS; try unfold Fin.castAdd; try unfold X.m; first | rfl | simp_all | ring | omega | grind | aesop)
