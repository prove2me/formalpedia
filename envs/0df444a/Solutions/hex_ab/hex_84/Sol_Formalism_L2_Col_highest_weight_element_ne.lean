-- Prove2me | solution 1 for Formalism.L2.Col.highest_weight_element_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:24.608421+00:00
-- url     : https://prove2.me/submissions/903db259-79b7-4628-9984-75e1039af138

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution : hwE Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL) ≠ 0 := by
  intro h0
  have h1 := hwE_sq Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL)
  rw [h0, zero_pow two_ne_zero, zero_eq_neg] at h1
  have h2 : (Examples₂.H0.d : ℕ) ≠ 0 := example_discriminant_pos.ne'
  exact h2 (by exact_mod_cast h1)
end Formalism.L2.Col
