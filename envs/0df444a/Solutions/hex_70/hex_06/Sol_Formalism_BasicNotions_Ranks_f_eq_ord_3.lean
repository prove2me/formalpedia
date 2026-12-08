-- Prove2me | solution 3 for Formalism.BasicNotions.Ranks.f_eq_ord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:06.56166+00:00
-- url     : https://prove2.me/submissions/3fc37939-464a-4a8e-8c77-2d5a81c68375

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FrobeniusOrbits Formalism.HC
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.Ranks
variable (R : Ranks)
theorem solution : R.f = 2 * R.ord := by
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
  | (try unfold R.f; try unfold R.ord; first | rfl | ring | abel | norm_num | simp_all | grind)
