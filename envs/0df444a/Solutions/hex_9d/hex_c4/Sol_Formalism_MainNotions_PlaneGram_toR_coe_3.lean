-- Prove2me | solution 3 for Formalism.MainNotions.PlaneGram.toR_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:02.540966+00:00
-- url     : https://prove2.me/submissions/8ab743e9-a517-4af5-b368-11744c01b9bb

import Definitions.hex_15.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MemPolKIff
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
theorem solution (n : ℤ) : toR (n : WithTop ℤ) = (((n : ℤ) : ℝ) : WithTop ℝ) := by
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
