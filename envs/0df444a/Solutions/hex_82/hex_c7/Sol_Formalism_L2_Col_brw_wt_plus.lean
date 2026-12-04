-- Prove2me | solution 1 for Formalism.L2.Col.brw_wt_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:09:06.026218+00:00
-- url     : https://prove2.me/submissions/e64be404-d2d7-4870-9430-840ed384c186

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
import Theorems.hex_dd.hex_89.Thm_Formalism_L2_Col_brw_wt_cast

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
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
variable {κ : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : Fin (κ + 1) → ℤ) :
    (wt (plus lam) : ℝ) = (wt lam : ℝ) - ((κ : ℝ) + 1) * (lam (Fin.last κ) : ℝ) := by
  rw [brw_wt_cast, brw_wt_cast]
  unfold plus
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring
end Formalism.L2.Col
