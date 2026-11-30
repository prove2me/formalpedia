-- Prove2me | solution 1 for Formalism.DivisionValues.shift_sum_e_finset
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:40:11.284851+00:00
-- url     : https://prove2.me/submissions/bd4a7a29-87a3-492b-8f39-dd9cae1717ac

import Mathlib
import Definitions.hex_39.hex_1b.Def_Formalism_QuotientMetricDivisors_DivIntoDualShift
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_f8.hex_ca.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ProdFormula
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_eb.hex_4c.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DivIntoDual
import Definitions.hex_10.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TwistedLatticeNaturality
import Theorems.hex_bf.hex_6b.Thm_Formalism_DivisionValues_shift_above_iff
import Theorems.hex_f7.hex_e2.Thm_Formalism_DivisionValues_shift_vw_nat_nonneg
import Theorems.hex_81.hex_2f.Thm_Formalism_DivisionValues_shift_sum_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix nonZeroDivisors
noncomputable section
open Formalism Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable [IsTotallyComplex K]
namespace Formalism.DivisionValues
theorem _root_.solution (p : ℕ) (hp : p.Prime) :
    ∑ w ∈ (shift_above_finite (K := K) p hp).toFinset, lw w * (vw w (p : K) : ℝ) = Real.log p := by
  rw [← (shift_sum_e (K := K) p hp).2]
  symm
  apply finsum_eq_sum_of_support_subset
  intro w hw
  simp only [Function.mem_support, ne_eq] at hw
  rw [Set.Finite.coe_toFinset, Set.mem_setOf_eq, shift_above_iff p hp]
  have h1 : (vw w (p : K) : ℝ) ≠ 0 := right_ne_zero_of_mul hw
  have h2 : vw w (p : K) ≠ 0 := by exact_mod_cast h1
  have h3 := shift_vw_nat_nonneg (K := K) p w
  omega
end Formalism.DivisionValues
