-- Prove2me | solution 3 for Formalism.WeaklyAdmissibleFiltrations.exwa_finrank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:31.232782+00:00
-- url     : https://prove2.me/submissions/1a8ed8f3-da09-4b7c-af85-748e7c433748

import Definitions.hex_43.hex_98.Def_Formalism_WeaklyAdmissibleFiltrations_CocyclesFunctorial
import Definitions.hex_d9.hex_3e.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_ExwaFiltrationNegOneEqSpanSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations
open Module
variable {LL : Type} [Field LL] {n : ℕ} [NeZero n]
theorem solution : finrank LL (ZMod n → LL) = n := by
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
  | (try unfold finrank; try unfold ZMod; first | rfl | ring | abel | norm_num | simp_all | grind)
