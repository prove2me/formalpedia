-- Prove2me | solution 1 for Formalism.L2.Col.HCShape.c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:38:13.545986+00:00
-- url     : https://prove2.me/submissions/34cbbf93-7692-4913-9160-ba771ac0f1ec

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
import Theorems.hex_82.hex_c7.Thm_Formalism_L2_Col_brw_wt_plus
import Theorems.hex_9d.hex_4b.Thm_Formalism_L2_Col_HCShape_c1
import Theorems.hex_3f.hex_ba.Thm_Formalism_L2_Col_kap_cast
import Theorems.hex_05.hex_76.Thm_Formalism_L2_Col_lamZ_last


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
variable {W}
variable {u : Pr.Word} {a b' S : ℝ}
namespace Formalism.L2.Col
namespace HCShape
theorem _root_.solution (h : HCShape W u a b' S) (τ : X.Tau) (hτ : τ ∈ W.tops) :
    (wt (plus (lamZ W u τ)) : ℝ) ≤ W.aTop u τ + (R.k : ℝ) * (W.bTop u τ + S) := by
  rw [brw_wt_plus, lamZ_last, kap_cast]
  have := h.c1 τ hτ
  push_cast
  linarith
end HCShape
end Formalism.L2.Col
