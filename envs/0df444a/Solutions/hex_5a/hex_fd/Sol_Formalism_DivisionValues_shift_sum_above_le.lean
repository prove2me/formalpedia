-- Prove2me | solution 1 for Formalism.DivisionValues.shift_sum_above_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:50:41.560945+00:00
-- url     : https://prove2.me/submissions/69a7fb9f-fdba-49ea-90a3-746ae0e3cd09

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
import Theorems.hex_8b.hex_e8.Thm_Formalism_DivisionValues_shift_lw_pos
import Theorems.hex_bf.hex_6b.Thm_Formalism_DivisionValues_shift_above_iff
import Theorems.hex_64.hex_01.Thm_Formalism_DivisionValues_shift_sum_e_finset
import Theorems.hex_81.hex_fa.Thm_Formalism_DivisionValues_shift_sum_above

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
    ∑ᶠ (w : HeightOneSpectrum (𝓞 K)) (_ : Above p w), lw w ≤ Real.log p := by
  rw [shift_sum_above (K := K) p hp, ← shift_sum_e_finset (K := K) p hp]
  apply Finset.sum_le_sum
  intro w hw
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, shift_above_iff p hp] at hw
  have h0 : (1 : ℤ) ≤ vw w (p : K) := by omega
  have h1 : (1 : ℝ) ≤ (vw w (p : K) : ℝ) := by exact_mod_cast h0
  have h2 := shift_lw_pos w
  nlinarith
end Formalism.DivisionValues
