-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.normal_weight_vector_zero_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:17.988586+00:00
-- url     : https://prove2.me/submissions/6cdb1823-5ae9-42ae-9a28-4548558a3e5c

import Mathlib
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc}
theorem solution (x : X.TT) : wN X ((x, true), 0) = 0 := by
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
  | (try unfold true; first | rfl | simp_all | ring | omega | grind | aesop)
