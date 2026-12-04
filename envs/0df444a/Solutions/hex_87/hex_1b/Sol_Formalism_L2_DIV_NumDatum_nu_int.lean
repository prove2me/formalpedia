-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.nu_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:15:58.368906+00:00
-- url     : https://prove2.me/submissions/1b45960c-f52e-4265-ab9e-d9a6f8872bea

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_46.hex_75.Thm_Formalism_L2_DIV_NumDatum_eQ_int
import Theorems.hex_f3.hex_e7.Thm_Formalism_L2_DIV_NumDatum_srcPar_half
import Theorems.hex_f7.hex_f0.Thm_Formalism_BasicNotions_DV_eQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution (δ : Code N) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ N.R.m) (z : RPl N.R) (i : ℕ) (hi : i < N.R.N (j - 1)) :
    ∃ a : ℤ, N.nu δ j z i = a := by
  have hNm : i < N.Nm := by
    unfold NumDatum.Nm Formalism.BasicNotions.Ranks.N at *
    have : (j - 1) * (N.R.t + 1) ≤ N.R.m * (N.R.t + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨a, ha⟩ := N.srcPar_half δ z i hNm
  obtain ⟨b, hb⟩ := N.eQ_int j z
  obtain ⟨s, hs⟩ := N.R.t_odd
  have ht : (N.R.t : ℚ) = 2 * s + 1 := by rw [hs]; push_cast; ring
  refine ⟨a + b - ((N.R.k : ℤ) + (2 * (j : ℤ) - 1) * (s + 1)) + i + 1, ?_⟩
  unfold NumDatum.nu Formalism.BasicNotions.Ranks.N
  rw [ha, hb]
  push_cast [Nat.cast_sub h1]
  rw [ht]
  ring
end Formalism.L2.DIV.NumDatum
