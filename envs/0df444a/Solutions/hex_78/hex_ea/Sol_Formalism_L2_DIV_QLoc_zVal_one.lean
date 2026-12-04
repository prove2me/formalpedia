-- Prove2me | solution 1 for Formalism.L2.DIV.QLoc.zVal_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:42.849801+00:00
-- url     : https://prove2.me/submissions/fdf4f022-0647-4bc2-ae2d-aeaf77f40dd6

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.L2.DIV.QLoc
namespace Formalism.L2.DIV.QLoc
theorem _root_.solution (q : ℝ) (r t : ℕ) (x : ℕ → ℂ) : zVal q r t 1 x = (zVal1 q r t : ℂ) := by
  have he : MainNotions.ZetaProductPairs.qE q (t + 1) (1 * t) = 1 := by
    unfold MainNotions.ZetaProductPairs.qE
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  unfold zVal zVal1
  rw [Finset.Ico_self, Finset.prod_empty, mul_one, he, mul_one, Nat.one_mul]
  congr 1
  ring
end Formalism.L2.DIV.QLoc
