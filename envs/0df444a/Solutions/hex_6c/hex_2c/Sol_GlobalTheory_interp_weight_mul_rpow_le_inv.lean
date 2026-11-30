-- Prove2me | solution 1 for GlobalTheory.interp_weight_mul_rpow_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:01:39.77152+00:00
-- url     : https://prove2.me/submissions/47e609f0-1398-419a-b720-15b32c75afbb

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_b7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvexCombinationMetricSandwich
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (t r R κ c : ℝ) (hr : 1 ≤ r) (hrR : r ≤ Real.sqrt R)
    (hR : 1 ≤ R) (hc : 0 ≤ c) (hκ : 2 * c + 2 < κ) (ht : t ≤ (r / R) ^ κ) :
    t * r ^ c ≤ R⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  rw [Real.sqrt_eq_rpow] at hrR
  have h1 : r / R ≤ R ^ (-(1 / 2) : ℝ) := by
    rw [div_le_iff₀ hR0]
    have : R ^ (-(1 / 2) : ℝ) * R = R ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_one hR0.ne']; norm_num
    rw [this]; exact hrR
  have h2 : (r / R) ^ κ ≤ R ^ (-(1 / 2) * κ) := by
    rw [Real.rpow_mul hR0.le]
    exact Real.rpow_le_rpow (div_nonneg hr0 hR0.le) h1 hκ0
  have h3 : r ^ c ≤ R ^ (1 / 2 * c) := by
    rw [Real.rpow_mul hR0.le]
    exact Real.rpow_le_rpow hr0 hrR hc
  calc t * r ^ c ≤ R ^ (-(1 / 2) * κ) * R ^ (1 / 2 * c) :=
        mul_le_mul (ht.trans h2) h3 (Real.rpow_nonneg hr0 _) (Real.rpow_nonneg hR0.le _)
    _ = R ^ (-(1 / 2) * κ + 1 / 2 * c) := (Real.rpow_add hR0 _ _).symm
    _ ≤ R ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    _ = R⁻¹ := Real.rpow_neg_one R
end GlobalTheory
