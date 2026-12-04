-- Prove2me | solution 1 for Formalism.L2.DIV.QLocVal.l2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:31:18.155596+00:00
-- url     : https://prove2.me/submissions/66dfa96b-0033-4a0b-a04b-0db8cd5925fd

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Theorems.hex_15.hex_f9.Thm_Formalism_L2_DIV_ell_num
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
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
open QLoc
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.DIV
namespace QLocVal
theorem _root_.solution {Z : DivX D} (h : QLocVal Z) : MainNotions.ZetaProductPairs.L2 Z := by
  intro μ v
  have hq : (1 : ℝ) < Z.qv μ v := by exact_mod_cast Z.qv_gt μ v
  refine ⟨fun j hj => h.typeDim μ v j hj, fun j h1 hj => ?_, ?_⟩
  · unfold MainNotions.ZetaProductPairs.ellQ
    rw [h.ZQ μ v j h1 hj]
    unfold zVal
    have key := ell_num hq D.R.r D.R.t (j * D.R.t) (Nat.le_mul_of_pos_left _ h1)
    rw [← mul_assoc, ← Complex.ofReal_mul, key]
  · unfold MainNotions.ZetaProductPairs.singleBlockLocalFactor
    rw [h.quotientLocalValueFirst μ v]
    unfold zVal1
    have key := ell_num hq D.R.r D.R.t D.R.t le_rfl
    have he : MainNotions.ZetaProductPairs.qE (Z.qv μ v) (D.R.t + 1) D.R.t = 1 := by
      unfold MainNotions.ZetaProductPairs.qE
      rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    rw [he, mul_one] at key
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← key]
    ring
end QLocVal
end Formalism.L2.DIV
