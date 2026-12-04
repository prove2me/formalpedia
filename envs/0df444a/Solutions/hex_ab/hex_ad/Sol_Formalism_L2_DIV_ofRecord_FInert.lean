-- Prove2me | solution 1 for Formalism.L2.DIV.ofRecord_FInert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:14:49.964151+00:00
-- url     : https://prove2.me/submissions/2ba8a212-fa13-4e3b-9686-1a3da80f9a46

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_8a.hex_9f.Thm_Formalism_L2_DIV_tauPl_bijective
import Theorems.hex_59.hex_0b.Thm_Formalism_L2_DIV_ofRecord_w
import Theorems.hex_64.hex_cc.Thm_Formalism_L2_DIV_ofRecord_ordP
import Theorems.hex_65.hex_4b.Thm_Formalism_L2_DIV_ofRecord_FOrb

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
include hh
namespace Formalism.L2.DIV
theorem _root_.solution {j : ℕ} (hj : 1 ≤ j) : (ofRecord D L Del h0).FInert j p = FInert D j p := by
  unfold NumDatum.FInert Formalism.BasicNotions.FInert
  have hc : ((ofRecord D L Del h0).cls p = PrimeClass.inertClass ∧ (ofRecord D L Del h0).hP p = 0) ↔
      (IsResidueClassZero D p ∧ Formalism.MainNotions.G.hP D p = 0) := by
    rw [hh]; exact Iff.rfl
  by_cases h : IsResidueClassZero D p ∧ Formalism.MainNotions.G.hP D p = 0
  · rw [if_pos (hc.2 h), if_pos h]
    have e1 : ∀ z : Bool × HH D, ((D.R.k : ℝ) - 1) * (ofRecord D L Del h0).w j z / ((p : ℝ) ^ 2 - 1) =
        ((D.R.k : ℝ) - 1) * wj D j (tauPl D z) / ((p : ℝ) ^ 2 - 1) := fun z => by
      rw [ofRecord_w D L Del h0 hj]; rfl
    exact (Finset.sum_congr rfl (fun z _ => e1 z)).trans
      ((tauPl_bijective D).sum_comp (fun τ => ((D.R.k : ℝ) - 1) * wj D j τ / ((p : ℝ) ^ 2 - 1)))
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h, ofRecord_ordP D L Del h0 hh]
    exact congrArg (· / (nP D p : ℝ))
      (Finset.sum_congr rfl (fun z _ => ofRecord_FOrb D L Del h0 hh hj z))
end Formalism.L2.DIV
