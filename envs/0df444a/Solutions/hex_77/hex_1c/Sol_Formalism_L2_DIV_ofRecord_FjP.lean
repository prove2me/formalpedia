-- Prove2me | solution 1 for Formalism.L2.DIV.ofRecord_FjP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:23:41.271028+00:00
-- url     : https://prove2.me/submissions/0083381c-b15f-4990-a714-257360c7aedb

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_2f.hex_42.Thm_Formalism_L2_DIV_NumDatum_not_dvd_of_inert
import Theorems.hex_50.hex_64.Thm_Formalism_L2_DIV_hP_eq_ofRecord
import Theorems.hex_ab.hex_ad.Thm_Formalism_L2_DIV_ofRecord_FInert
import Theorems.hex_75.hex_77.Thm_Formalism_L2_DIV_ofRecord_FRamD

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
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh
namespace Formalism.L2.DIV
theorem _root_.solution {j : ℕ} (hj : 1 ≤ j) {p : ℕ} (hp : p.Prime)
    (hG : (ofRecord D L Del h0).FTypeG j = FTypeG D j) : (ofRecord D L Del h0).FjP j p = FvalP L j p := by
  unfold NumDatum.FjP FvalP
  have hg : (p = (ofRecord D L Del h0).g 0 ∨ p = (ofRecord D L Del h0).g 1) ↔ p ∈ L.gTypes := by
    unfold SizeData₂.gTypes
    rw [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : p ∈ L.gTypes
  · rw [if_pos (hg.2 h1), if_pos h1, hG]
  · rw [if_neg (fun h => h1 (hg.1 h)), if_neg h1]
    by_cases h2 : D.host.cls p = PrimeClass.ramD
    · rw [if_pos (show (ofRecord D L Del h0).cls p = PrimeClass.ramD from h2), if_pos h2, ofRecord_FRamD D L Del h0 hj]
    · rw [if_neg (show ¬ (ofRecord D L Del h0).cls p = PrimeClass.ramD from h2), if_neg h2]
      by_cases h3 : (IsResidueClassZero D p ∨ IsSg D p) ∧ (p : ℝ) ≤ L.sc.X'' D.R.n
      · rw [if_pos (show ((ofRecord D L Del h0).cls p = PrimeClass.inertClass ∨ (ofRecord D L Del h0).cls p = PrimeClass.signal) ∧
          (p : ℝ) ≤ (ofRecord D L Del h0).sc.X'' (ofRecord D L Del h0).R.n from h3), if_pos h3,
          ofRecord_FInert D L Del h0 (hP_eq_ofRecord D L Del h0 hp (NumDatum.not_dvd_of_inert hp h3.1)) hj]
      · rw [if_neg (show ¬ (((ofRecord D L Del h0).cls p = PrimeClass.inertClass ∨
          (ofRecord D L Del h0).cls p = PrimeClass.signal) ∧
          (p : ℝ) ≤ (ofRecord D L Del h0).sc.X'' (ofRecord D L Del h0).R.n) from h3), if_neg h3]
end Formalism.L2.DIV
