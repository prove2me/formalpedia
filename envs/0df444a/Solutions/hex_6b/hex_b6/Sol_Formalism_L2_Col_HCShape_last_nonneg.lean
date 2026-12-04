-- Prove2me | solution 1 for Formalism.L2.Col.HCShape.last_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:52:55.828396+00:00
-- url     : https://prove2.me/submissions/48c4919e-fc9b-4a90-b69c-383264b44ffc

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
import Theorems.hex_8a.hex_ac.Thm_Formalism_L2_Col_bTop_eq_hc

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
theorem _root_.solution (h : HCShape W u a b' S) (τ : X.Tau) (hτ : τ ∉ W.tops) :
    ((R.k : ℝ) - 2) / 2 ≤ -(W.bTop u τ : ℝ) := by
  have h1 := h.oth_last τ hτ
  rw [bTop_eq_hc] at h1
  linarith
end HCShape
end Formalism.L2.Col
