-- Prove2me | solution 1 for Formalism.L2.DIV.hFrob_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:06:08.440154+00:00
-- url     : https://prove2.me/submissions/8177d514-a979-4ea1-adbb-2f0e763674aa

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_74.hex_ee.Thm_Formalism_BasicNotions_iotaHInv_iotaH
import Theorems.hex_7d.hex_42.Thm_Formalism_BasicNotions_iotaH_one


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
namespace Formalism.L2.DIV
theorem _root_.solution (e : ℕ) : hFrob e 5 = 1 := by
  have hc : Nat.Coprime 5 (2 ^ (e + 2)) := Nat.Coprime.pow_right _ (by norm_num)
  unfold hFrob
  rw [dif_pos hc]
  have hu : ZMod.unitOfCoprime 5 hc = Formalism.TwoAdicCyclotomicDecomposition.u5 (e + 2) := rfl
  rw [hu, ← iotaH_one, iotaHInv_iotaH]
end Formalism.L2.DIV
