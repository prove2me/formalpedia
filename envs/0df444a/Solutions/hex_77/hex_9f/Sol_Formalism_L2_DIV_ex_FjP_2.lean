-- Prove2me | solution 1 for Formalism.L2.DIV.ex_FjP_2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:06:47.090756+00:00
-- url     : https://prove2.me/submissions/22eb137c-a35f-4cbb-9bee-8e1c4515bdec

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_bc.hex_8d.Thm_Formalism_L2_DIV_NumDatum_FjP_split
import Theorems.hex_2c.hex_db.Thm_Formalism_BasicNotions_primeClass_two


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
namespace Formalism.L2.DIV
theorem _root_.solution : numEx.FjP 1 2 = 0 :=
  numEx.FjP_split 1 (p := 2) (by show ¬ (2 = 3697 ∨ 2 = 7393); norm_num) (Or.inr (Or.inl (primeClass_two hostEx.toHostRaw)))
end Formalism.L2.DIV
