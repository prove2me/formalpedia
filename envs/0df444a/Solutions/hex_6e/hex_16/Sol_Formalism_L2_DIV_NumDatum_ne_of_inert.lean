-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.ne_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:06:13.951538+00:00
-- url     : https://prove2.me/submissions/dd46e3bb-b93e-46d9-926f-03732646798a

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_77.hex_b7.Thm_Formalism_BasicNotions_primeClass_eq_inert_iff
import Theorems.hex_d3.hex_35.Thm_Formalism_BasicNotions_primeClass_eq_signal_iff
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small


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
theorem _root_.solution {φ : Formalism.HC.Frame} {H : Formalism.HC.HostRaw φ} {p : ℕ}
    (h : primeClass H p = PrimeClass.inertClass ∨ primeClass H p = PrimeClass.signal) :
    p ≠ 2 ∧ p ≠ H.q ∧ p ≠ H.d := by
  have h3 : p ∉ H.small ∧ p ≠ H.q ∧ p ≠ H.d := by
    rcases h with h | h
    · obtain ⟨a, b, c, -⟩ := (primeClass_eq_inert_iff H).1 h
      exact ⟨a, b, c⟩
    · obtain ⟨a, b, c, -⟩ := (primeClass_eq_signal_iff H).1 h
      exact ⟨a, b, c⟩
  exact ⟨fun e => h3.1 (e ▸ H.two_mem_small), h3.2⟩
end Formalism.L2.DIV.NumDatum
