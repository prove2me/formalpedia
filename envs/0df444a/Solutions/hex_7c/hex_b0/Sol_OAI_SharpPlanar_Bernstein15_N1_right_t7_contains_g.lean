-- Prove2me | solution 1 for OAI.SharpPlanar.Bernstein15.N1_right.t7_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T01:04:02.727538+00:00
-- url     : https://prove2.me/submissions/1f14a3bb-0f0b-4253-8bd5-1184c9c2e0ac

import Mathlib
import Definitions.hex_4d.hex_d0.Def_OAIQ098G079
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_47.hex_81.Def_OAIQ098G382
import Definitions.hex_ab.hex_48.Def_OAIQ098G846
import Definitions.hex_58.hex_f9.Def_OAIQ098G850
import Definitions.hex_ef.hex_af.Def_OAIQ098G1682
import Definitions.hex_6f.hex_25.Def_OAIQ098G1693
import Theorems.hex_b1.hex_09.Thm_OAI_SharpPlanar_CachedData_density0_contains_g
import Theorems.hex_3b.hex_c7.Thm_OAI_SharpPlanar_CachedData_ha15_1_9_contains_g
import Theorems.hex_b7.hex_9e.Thm_OAI_SharpPlanar_CachedData_hk15_1_9_contains_g
import Theorems.hex_a1.hex_e7.Thm_OAI_SharpPlanar_CachedData_hm15_0_1_9_sums_eq_g
import Theorems.hex_14.hex_14.Thm_OAI_SharpPlanar_CachedData_hm15_1_0_9_realContains_g
import Theorems.hex_5b.hex_25.Thm_OAI_SharpPlanar_IntegerBasis_coefficientBox_contains_g
import Theorems.hex_d8.hex_b9.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_add_g
import Theorems.hex_c1.hex_84.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_mul_g
import Theorems.hex_3c.hex_f8.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_scale_g
import Theorems.hex_fe.hex_a4.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_add_g
import Theorems.hex_ce.hex_45.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_scale_g
import Theorems.hex_ac.hex_f6.Thm_OAI_SharpPlanar_Numerical_inflate_contains_g
import Theorems.hex_1d.hex_90.Thm_OAI_SharpPlanar_cached_density_rule_contains_g
import Theorems.hex_ac.hex_a3.Thm_OAI_SharpPlanar_directMoment_rule_error_g
import Theorems.hex_15.hex_8d.Thm_OAI_SharpPlanar_table_range_mass_g
import Theorems.hex_0d.hex_d9.Thm_OAI_SharpPlanar_transformedMoment_rule_error_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerIntervals

lemma zeroBox_contains : zeroBox.Contains 0 := by simp [zeroBox,CBox.Contains,RBox.Contains]
end SharpPlanar.IntegerIntervals

namespace SharpPlanar.IntegerIntervals

lemma finSum_contains {N : ℕ} {f : Fin N → CBox} {g : Fin N → ℂ}
    (h : ∀ i, (f i).Contains (g i)) : (finSum f).Contains (∑ i, g i) := by
  induction N with
  | zero => simpa [finSum] using zeroBox_contains
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    exact CBox.contains_add_g (h 0) (ih (fun i => h i.succ))

end SharpPlanar.IntegerIntervals

end OAI
end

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
lemma fullAtomBox_contains (a tr : Bool) {kernel : Fin 7 → CBox} {m : ℝ} {ell : ℕ}
    (hk : ∀ j, (kernel j).Contains (fullFactor tr m ell ((j.val:ℝ)/6))) :
    (tableAtomBox a kernel).Contains (fullMomentAtom a tr m ell) := by
  have hh := finSum_contains (fun j : Fin 7 => CBox.contains_mul_g
    (CBox.contains_scale_g (coefficientBox_contains_g j.val) (if j.val=0 then 1 else 2) 1 (by norm_num)) (hk j))
  have hs := CBox.contains_scale_g hh (if a then 17 else -13) 1000 (by norm_num)
  change (tableAtomBox a kernel).Contains _ at hs
  convert hs using 1
  all_goals try with_reducible_and_instances rfl
  cases a <;> simp [fullMomentAtom,tableConstant]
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
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock15_11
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
namespace hm15_0_1_9
lemma checked : cachedMomentRuleBox density0 hk15_1_9 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq_g]
  decide +kernel
lemma contains : ans.Contains (fullMomentRule false true 15 9) := by
  rw [← checked]
  exact @cached_density_rule_contains_g density0 hk15_1_9 (tableDensity false) (fullFactor true 15 9) density0_contains_g hk15_1_9_contains_g
lemma atomChecked : tableAtomBox false ha15_1_9 = atomAnswer := by decide +kernel
lemma atomContains : atomAnswer.Contains (fullMomentAtom false true 15 9) := by
  rw [← atomChecked]
  exact @fullAtomBox_contains false true ha15_1_9 15 9 ha15_1_9_contains_g
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma realContains : realAnswer.Contains (fullMoment false true 15 9) := by
  rw [← realChecked]
  exact fullMoment_contains atomContains contains (by norm_num) (by norm_num)
end hm15_0_1_9
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein15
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

namespace SharpPlanar.Bernstein15
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N1_right
lemma t7_checked : ((hm15_1_0_9.realAnswer).add hm15_0_1_9.realAnswer).scale (1) 128=t7 := by decide +kernel
lemma t7_contains_g_oai : t7.Contains (sourcePower true 15 (1/2) 2 7) := by
  rw [← t7_checked]
  convert RBox.contains_scale_g (RBox.contains_add_g hm15_1_0_9.realContains_g hm15_0_1_9.realContains) (1) 128 (by norm_num) using 1
  all_goals try with_reducible_and_instances rfl
  norm_num [sourcePower,normalizedH]
end N1_right
end SharpPlanar.Bernstein15

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.Bernstein15.N1_right.t7_contains_g_oai := @OAI.SharpPlanar.Bernstein15.N1_right.t7_contains_g_oai
