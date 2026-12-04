-- Prove2me | solution 1 for Formalism.L2.DIV.ofRecord_EatC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:07:11.277174+00:00
-- url     : https://prove2.me/submissions/32abced7-6f7e-4680-be34-09ebb09a1e13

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
theorem _root_.solution (c : ErrC) {j : ℕ} (hj : 1 ≤ j) (p : ℕ) :
    (ofRecord D L Del h0).EatC c.dig j p = EatC L c j p := by
  have s : (∑ z : Bool × HH D, (ofRecord D L Del h0).w j z) = ∑ τ : D.what₂.Tau, wj D j τ :=
    (Finset.sum_congr rfl (fun z _ => ofRecord_w D L Del h0 hj z)).trans
      ((tauPl_bijective D).sum_comp (fun τ => wj D j τ))
  have e : (ofRecord D L Del h0).EatC c.dig j p =
      c.dig * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a +
        (∑ z : Bool × HH D, (ofRecord D L Del h0).w j z) / ((p : ℝ) ^ 2 - 1) := rfl
  rw [e, s]
  rfl
end Formalism.L2.DIV
