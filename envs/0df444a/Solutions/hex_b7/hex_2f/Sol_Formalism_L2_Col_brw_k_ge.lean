-- Prove2me | solution 1 for Formalism.L2.Col.brw_k_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:53:34.703367+00:00
-- url     : https://prove2.me/submissions/33f5dd1a-c53c-4bb0-81fb-aabe7555c801

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero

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
theorem _root_.solution (R : Ranks) : (5 : ℝ) ≤ (R.k : ℝ) := by
  have h1 := R.m_add_three_le_k
  have h2 := R.two_le_m
  exact_mod_cast (by omega : 5 ≤ R.k)
end Formalism.L2.Col
