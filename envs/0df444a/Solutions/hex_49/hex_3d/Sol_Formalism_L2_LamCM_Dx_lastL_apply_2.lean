-- Prove2me | solution 2 for Formalism.L2.LamCM.Dx.lastL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:21.762214+00:00
-- url     : https://prove2.me/submissions/64e1d950-404d-48fa-a158-0d23b0747451

import Mathlib
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CmNumbersLink
import Definitions.hex_2c.hex_b8.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_AbsNormEqRelIndexMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LamCM
open NumberField IsDedekindDomain
open scoped nonZeroDivisors ComplexOrder
open Formalism.L2.LamCM.Dx
variable {K : Type} [Field K] [NumberField K]
theorem solution {n : ℕ} (v : Fin (n+1) → K) : lastL K n v = v (Fin.last n) := by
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
  | (try unfold lastL; try unfold Fin.last; first | rfl | simp_all | ring | omega | grind | aesop)
