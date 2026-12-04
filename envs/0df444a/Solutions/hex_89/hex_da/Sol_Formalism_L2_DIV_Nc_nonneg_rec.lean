-- Prove2me | solution 1 for Formalism.L2.DIV.Nc_nonneg_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:26:38.215431+00:00
-- url     : https://prove2.me/submissions/bf73481a-1000-4b64-8077-72b487cd3b63

import Mathlib
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
import Definitions.hex_71.hex_c2.Def_Formalism_AdicCompletionExports_NonnegativeDivisors_Imports
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_1f.hex_a1.Def_Formalism_LocalToGlobal_Divisibility_LinkDefN
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.MainNotions Formalism.AdicCompletionExports.NonnegativeDivisors
variable {D : D7}
namespace Formalism.L2.DIV
theorem _root_.solution (L : SizeData₂ D) : 0 ≤ L.Nc := by
  have hx : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  have h1 := Real.rpow_pos_of_pos hx L.sc.eps
  have h2 := Real.rpow_pos_of_pos hx (-L.sc.eps)
  unfold SizeData₂.Nc budgetNc rankBudget bSize
  refine div_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) h2.le))
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le) h1.le
end Formalism.L2.DIV
