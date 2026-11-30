-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.hm24_1_0_6.realContains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T00:03:03.653962+00:00
-- url     : https://prove2.me/submissions/e374357d-79bd-4268-90e8-0837c9993b05

import Mathlib
import Definitions.hex_4d.hex_d0.Def_OAIQ098G079
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_07.hex_22.Def_OAIQ098G1035
import Definitions.hex_d7.hex_1d.Def_OAIQ098G1049
import Definitions.hex_ef.hex_af.Def_OAIQ098G1682
import Theorems.hex_68.hex_88.Thm_OAI_SharpPlanar_CachedData_density1_contains_g
import Theorems.hex_51.hex_f0.Thm_OAI_SharpPlanar_CachedData_hk24_0_6_contains_g
import Theorems.hex_4c.hex_98.Thm_OAI_SharpPlanar_CachedData_hm24_1_0_6_atomContains_g
import Theorems.hex_33.hex_47.Thm_OAI_SharpPlanar_CachedData_hm24_1_0_6_sums_eq_g
import Theorems.hex_d8.hex_b9.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_add_g
import Theorems.hex_ac.hex_f6.Thm_OAI_SharpPlanar_Numerical_inflate_contains_g
import Theorems.hex_1d.hex_90.Thm_OAI_SharpPlanar_cached_density_rule_contains_g
import Theorems.hex_ac.hex_a3.Thm_OAI_SharpPlanar_directMoment_rule_error_g
import Theorems.hex_15.hex_8d.Thm_OAI_SharpPlanar_table_range_mass_g
import Theorems.hex_0d.hex_d9.Thm_OAI_SharpPlanar_transformedMoment_rule_error_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_HighMomentsBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Interval enclosures for direct and transformed moments of arbitrary order -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid Numerical
lemma fullMoment_error (a tr : Bool) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 100) (ell : ℕ) :
    ‖fullMomentIntegral a tr m ell-fullMomentRule a tr m ell‖ < 1/10^22 := by
  cases tr
  · exact directMoment_rule_error_g _ _ (table_range_mass_g a) hm0 hm1 (by norm_num) ell
  · exact transformedMoment_rule_error_g _ _ (table_range_mass_g a) hm0 hm1 (by norm_num) ell
lemma fullMoment_contains {a tr : Bool} {m : ℝ} {ell : ℕ} {ab rb : CBox}
    (ha : ab.Contains (fullMomentAtom a tr m ell))
    (hr : rb.Contains (fullMomentRule a tr m ell)) (hm0 : 0 ≤ m) (hm1 : m ≤ 100) :
    (inflate (ab.add rb).re).Contains (fullMoment a tr m ell) := by
  apply inflate_contains_g (CBox.contains_add_g ha hr).1
  unfold fullMoment
  have he := (Complex.abs_re_le_norm (fullMomentIntegral a tr m ell-fullMomentRule a tr m ell)).trans_lt
    (fullMoment_error a tr hm0 hm1 ell)
  simpa only [Complex.add_re,Complex.sub_re,add_sub_add_left_eq_sub] using he
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock24_0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
namespace hm24_1_0_6
lemma checked : cachedMomentRuleBox density1 hk24_0_6 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq_g]
  decide +kernel
lemma contains : ans.Contains (fullMomentRule true false 24 6) := by
  rw [← checked]
  exact @cached_density_rule_contains_g density1 hk24_0_6 (tableDensity true) (fullFactor false 24 6) density1_contains_g hk24_0_6_contains_g
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma realContains_g_oai : realAnswer.Contains (fullMoment true false 24 6) := by
  rw [← realChecked]
  exact fullMoment_contains atomContains_g contains (by norm_num) (by norm_num)
end hm24_1_0_6
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.hm24_1_0_6.realContains_g_oai := @OAI.SharpPlanar.CachedData.hm24_1_0_6.realContains_g_oai
