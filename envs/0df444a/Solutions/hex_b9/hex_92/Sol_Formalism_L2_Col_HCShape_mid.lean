-- Prove2me | solution 1 for Formalism.L2.Col.HCShape.mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:17:44.195364+00:00
-- url     : https://prove2.me/submissions/cc3b9632-e31a-49f3-8415-d41608e65cbc

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
import Theorems.hex_af.hex_1d.Thm_Formalism_L2_Col_lamZ_eq_hc
import Theorems.hex_a0.hex_16.Thm_P2M_Formalism_L2_Col_brw_kap_cast__c9c634880b52
import Theorems.hex_e3.hex_72.Thm_Formalism_L2_Col_HCCloud_ext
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
variable {W}
variable {u : Pr.Word} {a b' S : ℝ}
namespace Formalism.L2.Col
namespace HCShape
theorem _root_.solution (h : HCShape W u a b' S) (τ : X.Tau) (i : Fin (kap R + 1)) (h0 : i ≠ 0) (h1 : i ≠ Fin.last (kap R)) :
    -((R.k : ℝ) / 2) ≤ (lamZ W u τ i : ℝ) ∧ (lamZ W u τ i : ℝ) ≤ S + (R.k : ℝ) / 2 - 3 / 2 := by
  have hk := kap_succ_k R
  have i0 : 0 < i.1 := Nat.pos_of_ne_zero fun e => h0 (Fin.ext e)
  have i1 : i.1 < kap R := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun e => h1 (Fin.ext e)
  have hc := h.cloud τ (kIdx i) i0 (by show i.1 < R.k - 1; omega)
  rw [lamZ_eq_hc]
  have c0 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast i0
  have c1 : (i.1 : ℝ) + 1 ≤ (kap R : ℝ) := by exact_mod_cast i1
  rw [brw_kap_cast'] at c1
  constructor <;> linarith [hc.1, hc.2]
end HCShape
end Formalism.L2.Col
