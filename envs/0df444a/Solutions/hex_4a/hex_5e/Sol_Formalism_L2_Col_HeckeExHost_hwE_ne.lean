-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.hwE_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:55:47.731065+00:00
-- url     : https://prove2.me/submissions/0e7d3e88-f9a6-4def-9300-6b8fb9bbf4d8

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
  (hE : H.EQ ≤ LL)
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution : hwE H.toHostRaw ι LL hE ≠ 0 := by
  intro h
  have h1 := hwE_sq H.toHostRaw ι LL hE
  rw [h, zero_pow two_ne_zero, zero_eq_neg] at h1
  have hd : (H.d : (hostFields H.toHostRaw ι LL hE).E) ≠ 0 := Nat.cast_ne_zero.2 H.hyp.2.1.ne_zero
  exact hd h1
end Formalism.L2.Col.HeckeExHost
