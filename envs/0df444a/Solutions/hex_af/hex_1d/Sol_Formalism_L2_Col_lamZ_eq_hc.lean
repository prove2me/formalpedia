-- Prove2me | solution 1 for Formalism.L2.Col.lamZ_eq_hc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:53:43.929837+00:00
-- url     : https://prove2.me/submissions/f04c8547-d8be-4715-b64d-c09060d3357e

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
import Theorems.hex_34.hex_f4.Thm_Formalism_L2_Col_Wts_lamN_eq
import Theorems.hex_c6.hex_47.Thm_Formalism_L2_Col_Wts_lamTrue_zero
import Theorems.hex_4f.hex_e2.Thm_Formalism_L2_Col_kap_succ_k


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
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (τ : X.Tau) (i : Fin (kap R + 1)) :
    (lamZ W u τ i : ℝ) = (((W.hc u τ).u (kIdx i) : ℚ) : ℝ) - ((R.k : ℝ) - 1) / 2 + (i.1 : ℝ) := by
  have hi : i.1 < R.k := lt_of_lt_of_eq i.2 (kap_succ_k R)
  have h1 : ((lamZ W u τ i : ℤ) : ℚ) = (W.hc u τ).u (kIdx i) - (((R.k : ℚ) - 1) / 2 - (i.1 : ℚ)) := by
    unfold lamZ castW
    rw [Wts.lamTrue_zero, Wts.lamN_eq W u (Nat.zero_le _) τ]
    have hi' : (Fin.cast (kap_succ R) i).1 < R.k := hi
    rw [dif_pos hi']
    rfl
  have h2 : (((lamZ W u τ i : ℤ) : ℚ) : ℝ) =
      (((W.hc u τ).u (kIdx i) - (((R.k : ℚ) - 1) / 2 - (i.1 : ℚ)) : ℚ) : ℝ) := by rw [h1]
  push_cast at h2
  rw [h2]
  ring
end Formalism.L2.Col
