-- Prove2me | solution 3 for Formalism.MainNotions.flipOneThree.Pf.be_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:30:04.908378+00:00
-- url     : https://prove2.me/submissions/6fb70554-1125-416c-ac42-0480651de398

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
theorem solution (F : Vsp R.Kf lam0) (G G' : Module.Dual R.Kf (Vsp R.Kf lam0)) :
    be p 1 lam0 F (G + G') = be p 1 lam0 F G + be p 1 lam0 F G' := by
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
  | (try unfold lam0; first | rfl | ring | abel | norm_num | simp_all | grind)
