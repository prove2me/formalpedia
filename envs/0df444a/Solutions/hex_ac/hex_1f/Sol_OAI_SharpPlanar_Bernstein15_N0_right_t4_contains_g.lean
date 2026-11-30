-- Prove2me | solution 1 for OAI.SharpPlanar.Bernstein15.N0_right.t4_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T05:07:25.905648+00:00
-- url     : https://prove2.me/submissions/5f9a09bf-3eef-4959-ae94-322cdca5ba78

import Mathlib
import Definitions.hex_4d.hex_d0.Def_OAIQ098G079
import Definitions.hex_2b.hex_c3.Def_OAIQ098G091
import Definitions.hex_32.hex_31.Def_OAIQ098G302
import Definitions.hex_47.hex_81.Def_OAIQ098G382
import Definitions.hex_09.hex_b0.Def_OAIQ098G383
import Definitions.hex_11.hex_7b.Def_OAIQ098G388
import Definitions.hex_a9.hex_b6.Def_OAIQ098G411
import Definitions.hex_c9.hex_40.Def_OAIQ098G830
import Definitions.hex_bd.hex_28.Def_OAIQ098G862
import Definitions.hex_4a.hex_8e.Def_OAIQ098G867
import Definitions.hex_49.hex_20.Def_OAIQ098G1490
import Definitions.hex_ef.hex_af.Def_OAIQ098G1682
import Definitions.hex_6f.hex_25.Def_OAIQ098G1693
import Theorems.hex_42.hex_39.Thm_OAI_SharpPlanar_CachedData_atomPoint0_contains_g
import Theorems.hex_4e.hex_e2.Thm_OAI_SharpPlanar_CachedData_atomPoint1_contains_g
import Theorems.hex_49.hex_b5.Thm_OAI_SharpPlanar_CachedData_atomPoint2_contains_g
import Theorems.hex_a8.hex_34.Thm_OAI_SharpPlanar_CachedData_atomPoint3_contains_g
import Theorems.hex_23.hex_9e.Thm_OAI_SharpPlanar_CachedData_atomPoint4_contains_g
import Theorems.hex_c5.hex_98.Thm_OAI_SharpPlanar_CachedData_atomPoint5_contains_g
import Theorems.hex_28.hex_26.Thm_OAI_SharpPlanar_CachedData_atomPoint6_contains_g
import Theorems.hex_68.hex_88.Thm_OAI_SharpPlanar_CachedData_density1_contains_g
import Theorems.hex_23.hex_48.Thm_OAI_SharpPlanar_CachedData_hm15_0_0_6_realContains_g
import Theorems.hex_31.hex_63.Thm_OAI_SharpPlanar_CachedData_hm15_1_1_6_sums_eq_g
import Theorems.hex_c0.hex_7b.Thm_OAI_SharpPlanar_CachedData_kernel15_0_r5_eq_g
import Theorems.hex_46.hex_aa.Thm_OAI_SharpPlanar_CachedData_mpower1_5_contains_g
import Theorems.hex_b5.hex_a2.Thm_OAI_SharpPlanar_CachedData_mpower1_6_eq_g
import Theorems.hex_a7.hex_99.Thm_OAI_SharpPlanar_CachedData_trans15_contains_g
import Theorems.hex_5b.hex_25.Thm_OAI_SharpPlanar_IntegerBasis_coefficientBox_contains_g
import Theorems.hex_e8.hex_8a.Thm_OAI_SharpPlanar_IntegerBasis_pointLambda_eq_g
import Theorems.hex_f5.hex_3a.Thm_OAI_SharpPlanar_IntegerBasis_pointZ_eq_g
import Theorems.hex_42.hex_df.Thm_OAI_SharpPlanar_IntegerGrid_gridRows_contains_g
import Theorems.hex_d8.hex_b9.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_add_g
import Theorems.hex_c1.hex_84.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_mul_g
import Theorems.hex_28.hex_af.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_powFast_g
import Theorems.hex_3c.hex_f8.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_scale_g
import Theorems.hex_fe.hex_a4.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_add_g
import Theorems.hex_ce.hex_45.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_scale_g
import Theorems.hex_65.hex_5e.Thm_OAI_SharpPlanar_IntegerIntervals_piI_contains_g
import Theorems.hex_8a.hex_74.Thm_OAI_SharpPlanar_IntegerIntervals_rcast_contains_g
import Theorems.hex_ac.hex_f6.Thm_OAI_SharpPlanar_Numerical_inflate_contains_g
import Theorems.hex_1d.hex_90.Thm_OAI_SharpPlanar_cached_density_rule_contains_g
import Theorems.hex_00.hex_8c.Thm_OAI_SharpPlanar_complexLambda_ofReal_g
import Theorems.hex_c3.hex_79.Thm_OAI_SharpPlanar_complexZ_ofReal_g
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

namespace SharpPlanar.IntegerBasis
open IntegerIntervals

lemma kernel0Box_contains {p : PointBox} {t : ℝ} (hp : p.Contains t) {m : ℕ}
    (hm : m < 128) : (kernel0Box p m).Contains
      (lambda t*Complex.exp (Complex.I*Real.pi*z t*m)) := by
  have he := CBox.contains_powFast_g hp.2.2.2.2 9 (4*m) (by omega)
  rw [← Complex.exp_nat_mul] at he
  have hz := CBox.contains_mul_g hp.2.1 he
  unfold kernel0Box
  convert hz using 1
  all_goals try with_reducible_and_instances rfl
  rw [pointLambda_eq_g,pointZ_eq_g]
  congr 2
  push_cast
  ring

end SharpPlanar.IntegerBasis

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
-- module Solutions.OAIQ098_PP.PlanarPacking_MomentRecurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recurrences for the direct and transformed Gaussian moments -/

namespace SharpPlanar
open ComplexConjugate
open IntegerIntervals IntegerBasis
lemma direct_factor_step (m : ℝ) (ell : ℕ) (t : ℂ) :
    complexDirectFactor m 1 (ell+1) t = complexDirectFactor m 1 ell t *
      (Complex.I*Real.pi*t) / ((ell+1:ℕ):ℂ) := by
  unfold complexDirectFactor
  simp only [Complex.ofReal_one,mul_one,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring
lemma transformed_factor_step (m : ℝ) (ell : ℕ) (t : ℂ) :
    complexTransformedFactor m 1 (ell+1) t = complexTransformedFactor m 1 ell t *
      (Complex.I*Real.pi*complexZ t) / ((ell+1:ℕ):ℂ) := by
  unfold complexTransformedFactor
  simp only [Complex.ofReal_one,mul_one,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring

lemma transformed_factor_zero_contains {a : CBox} {t : ℝ} {m : ℕ}
    (ha : a.Contains (lambda t*Complex.exp (Complex.I*Real.pi*z t*m))) :
    a.Contains (complexTransformedFactor m 1 0 t) := by
  simpa only [complexTransformedFactor,complexZ_ofReal_g,complexLambda_ofReal_g,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,mul_one,Complex.ofReal_natCast] using ha
lemma factor_step_contains {a b : CBox} {w z : ℂ} (ha : a.Contains w)
    (hb : b.Contains z) (ell : ℕ) :
    ((a.mul b).scale 1 (ell+1)).Contains (w*z/((ell+1:ℕ):ℂ)) := by
  have hh := CBox.contains_scale_g (CBox.contains_mul_g ha hb) 1 (ell+1) (by omega)
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (push_cast <;> ring)
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_AtomKernels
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
open IntegerIntervals IntegerBasis IntegerGrid
lemma atomPoints_contains (j : Fin 7) : (atomPoints j).Contains ((j.val:ℝ)/6) := by
  fin_cases j
  · simpa [atomPoints] using atomPoint0_contains_g
  · simpa [atomPoints] using atomPoint1_contains_g
  · simpa [atomPoints] using atomPoint2_contains_g
  · simpa [atomPoints] using atomPoint3_contains_g
  · simpa [atomPoints] using atomPoint4_contains_g
  · simpa [atomPoints] using atomPoint5_contains_g
  · simpa [atomPoints] using atomPoint6_contains_g
lemma atomKernel15_0_eq (j : Fin 7) : atomKernel15_0 j = kernel0Box (atomPoints j) 15 := by
  fin_cases j <;> decide +kernel
lemma atomKernel15_0_contains (j : Fin 7) : (atomKernel15_0 j).Contains
    (complexTransformedFactor 15 1 0 ((j.val:ℝ)/6)) := by
  rw [atomKernel15_0_eq]
  have hh := kernel0Box_contains (atomPoints_contains j) (m:=15) (by decide)
  have h0 := transformed_factor_zero_contains hh
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h0
end SharpPlanar.CachedData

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
lemma fullFactor_step_contains {a b : CBox} {tr : Bool} {m : ℝ} {ell : ℕ} {t : ℝ}
    (ha : a.Contains (fullFactor tr m ell t))
    (hb : b.Contains (Complex.I*Real.pi*(if tr then z t else (t:ℂ)))) :
    ((a.mul b).scale 1 (ell+1)).Contains (fullFactor tr m (ell+1) t) := by
  cases tr
  · change a.Contains (complexDirectFactor m 1 ell t) at ha
    change b.Contains (Complex.I*Real.pi*t) at hb
    change ((a.mul b).scale 1 (ell+1)).Contains (complexDirectFactor m 1 (ell+1) t)
    rw [direct_factor_step]
    exact factor_step_contains ha hb ell
  · change a.Contains (complexTransformedFactor m 1 ell t) at ha
    change b.Contains (Complex.I*Real.pi*z t) at hb
    change ((a.mul b).scale 1 (ell+1)).Contains (complexTransformedFactor m 1 (ell+1) t)
    rw [transformed_factor_step,complexZ_ofReal_g]
    exact factor_step_contains ha hb ell
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_KernelValues20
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
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma kernel15_0_r0_0_eq : ∀ k : Fin 16, kernel15_0Expr 0 0 k = kernel15_0_r0_0 k := by decide +kernel
lemma kernel15_0_r0_1_eq : ∀ k : Fin 16, kernel15_0Expr 0 1 k = kernel15_0_r0_1 k := by decide +kernel
lemma kernel15_0_r0_2_eq : ∀ k : Fin 16, kernel15_0Expr 0 2 k = kernel15_0_r0_2 k := by decide +kernel
lemma kernel15_0_r0_3_eq : ∀ k : Fin 16, kernel15_0Expr 0 3 k = kernel15_0_r0_3 k := by decide +kernel
lemma kernel15_0_r0_4_eq : ∀ k : Fin 16, kernel15_0Expr 0 4 k = kernel15_0_r0_4 k := by decide +kernel
lemma kernel15_0_r0_5_eq : ∀ k : Fin 16, kernel15_0Expr 0 5 k = kernel15_0_r0_5 k := by decide +kernel
lemma kernel15_0_r0_6_eq : ∀ k : Fin 16, kernel15_0Expr 0 6 k = kernel15_0_r0_6 k := by decide +kernel
lemma kernel15_0_r0_7_eq : ∀ k : Fin 16, kernel15_0Expr 0 7 k = kernel15_0_r0_7 k := by decide +kernel
lemma kernel15_0_r0_8_eq : ∀ k : Fin 16, kernel15_0Expr 0 8 k = kernel15_0_r0_8 k := by decide +kernel
lemma kernel15_0_r0_9_eq : ∀ k : Fin 16, kernel15_0Expr 0 9 k = kernel15_0_r0_9 k := by decide +kernel
lemma kernel15_0_r0_10_eq : ∀ k : Fin 16, kernel15_0Expr 0 10 k = kernel15_0_r0_10 k := by decide +kernel
lemma kernel15_0_r0_11_eq : ∀ k : Fin 16, kernel15_0Expr 0 11 k = kernel15_0_r0_11 k := by decide +kernel
lemma kernel15_0_r0_12_eq : ∀ k : Fin 16, kernel15_0Expr 0 12 k = kernel15_0_r0_12 k := by decide +kernel
lemma kernel15_0_r0_13_eq : ∀ k : Fin 16, kernel15_0Expr 0 13 k = kernel15_0_r0_13 k := by decide +kernel
lemma kernel15_0_r0_14_eq : ∀ k : Fin 16, kernel15_0Expr 0 14 k = kernel15_0_r0_14 k := by decide +kernel
lemma kernel15_0_r0_15_eq : ∀ k : Fin 16, kernel15_0Expr 0 15 k = kernel15_0_r0_15 k := by decide +kernel
lemma kernel15_0_r0_eq (i k : Fin 16) : kernel15_0Expr 0 i k = kernel15_0_r0 i k := by
  fin_cases i
  · exact kernel15_0_r0_0_eq k
  · exact kernel15_0_r0_1_eq k
  · exact kernel15_0_r0_2_eq k
  · exact kernel15_0_r0_3_eq k
  · exact kernel15_0_r0_4_eq k
  · exact kernel15_0_r0_5_eq k
  · exact kernel15_0_r0_6_eq k
  · exact kernel15_0_r0_7_eq k
  · exact kernel15_0_r0_8_eq k
  · exact kernel15_0_r0_9_eq k
  · exact kernel15_0_r0_10_eq k
  · exact kernel15_0_r0_11_eq k
  · exact kernel15_0_r0_12_eq k
  · exact kernel15_0_r0_13_eq k
  · exact kernel15_0_r0_14_eq k
  · exact kernel15_0_r0_15_eq k
lemma kernel15_0_r1_0_eq : ∀ k : Fin 16, kernel15_0Expr 1 0 k = kernel15_0_r1_0 k := by decide +kernel
lemma kernel15_0_r1_1_eq : ∀ k : Fin 16, kernel15_0Expr 1 1 k = kernel15_0_r1_1 k := by decide +kernel
lemma kernel15_0_r1_2_eq : ∀ k : Fin 16, kernel15_0Expr 1 2 k = kernel15_0_r1_2 k := by decide +kernel
lemma kernel15_0_r1_3_eq : ∀ k : Fin 16, kernel15_0Expr 1 3 k = kernel15_0_r1_3 k := by decide +kernel
lemma kernel15_0_r1_4_eq : ∀ k : Fin 16, kernel15_0Expr 1 4 k = kernel15_0_r1_4 k := by decide +kernel
lemma kernel15_0_r1_5_eq : ∀ k : Fin 16, kernel15_0Expr 1 5 k = kernel15_0_r1_5 k := by decide +kernel
lemma kernel15_0_r1_6_eq : ∀ k : Fin 16, kernel15_0Expr 1 6 k = kernel15_0_r1_6 k := by decide +kernel
lemma kernel15_0_r1_7_eq : ∀ k : Fin 16, kernel15_0Expr 1 7 k = kernel15_0_r1_7 k := by decide +kernel
lemma kernel15_0_r1_8_eq : ∀ k : Fin 16, kernel15_0Expr 1 8 k = kernel15_0_r1_8 k := by decide +kernel
lemma kernel15_0_r1_9_eq : ∀ k : Fin 16, kernel15_0Expr 1 9 k = kernel15_0_r1_9 k := by decide +kernel
lemma kernel15_0_r1_10_eq : ∀ k : Fin 16, kernel15_0Expr 1 10 k = kernel15_0_r1_10 k := by decide +kernel
lemma kernel15_0_r1_11_eq : ∀ k : Fin 16, kernel15_0Expr 1 11 k = kernel15_0_r1_11 k := by decide +kernel
lemma kernel15_0_r1_12_eq : ∀ k : Fin 16, kernel15_0Expr 1 12 k = kernel15_0_r1_12 k := by decide +kernel
lemma kernel15_0_r1_13_eq : ∀ k : Fin 16, kernel15_0Expr 1 13 k = kernel15_0_r1_13 k := by decide +kernel
lemma kernel15_0_r1_14_eq : ∀ k : Fin 16, kernel15_0Expr 1 14 k = kernel15_0_r1_14 k := by decide +kernel
lemma kernel15_0_r1_15_eq : ∀ k : Fin 16, kernel15_0Expr 1 15 k = kernel15_0_r1_15 k := by decide +kernel
lemma kernel15_0_r1_eq (i k : Fin 16) : kernel15_0Expr 1 i k = kernel15_0_r1 i k := by
  fin_cases i
  · exact kernel15_0_r1_0_eq k
  · exact kernel15_0_r1_1_eq k
  · exact kernel15_0_r1_2_eq k
  · exact kernel15_0_r1_3_eq k
  · exact kernel15_0_r1_4_eq k
  · exact kernel15_0_r1_5_eq k
  · exact kernel15_0_r1_6_eq k
  · exact kernel15_0_r1_7_eq k
  · exact kernel15_0_r1_8_eq k
  · exact kernel15_0_r1_9_eq k
  · exact kernel15_0_r1_10_eq k
  · exact kernel15_0_r1_11_eq k
  · exact kernel15_0_r1_12_eq k
  · exact kernel15_0_r1_13_eq k
  · exact kernel15_0_r1_14_eq k
  · exact kernel15_0_r1_15_eq k
lemma kernel15_0_r2_0_eq : ∀ k : Fin 16, kernel15_0Expr 2 0 k = kernel15_0_r2_0 k := by decide +kernel
lemma kernel15_0_r2_1_eq : ∀ k : Fin 16, kernel15_0Expr 2 1 k = kernel15_0_r2_1 k := by decide +kernel
lemma kernel15_0_r2_2_eq : ∀ k : Fin 16, kernel15_0Expr 2 2 k = kernel15_0_r2_2 k := by decide +kernel
lemma kernel15_0_r2_3_eq : ∀ k : Fin 16, kernel15_0Expr 2 3 k = kernel15_0_r2_3 k := by decide +kernel
lemma kernel15_0_r2_4_eq : ∀ k : Fin 16, kernel15_0Expr 2 4 k = kernel15_0_r2_4 k := by decide +kernel
lemma kernel15_0_r2_5_eq : ∀ k : Fin 16, kernel15_0Expr 2 5 k = kernel15_0_r2_5 k := by decide +kernel
lemma kernel15_0_r2_6_eq : ∀ k : Fin 16, kernel15_0Expr 2 6 k = kernel15_0_r2_6 k := by decide +kernel
lemma kernel15_0_r2_7_eq : ∀ k : Fin 16, kernel15_0Expr 2 7 k = kernel15_0_r2_7 k := by decide +kernel
lemma kernel15_0_r2_8_eq : ∀ k : Fin 16, kernel15_0Expr 2 8 k = kernel15_0_r2_8 k := by decide +kernel
lemma kernel15_0_r2_9_eq : ∀ k : Fin 16, kernel15_0Expr 2 9 k = kernel15_0_r2_9 k := by decide +kernel
lemma kernel15_0_r2_10_eq : ∀ k : Fin 16, kernel15_0Expr 2 10 k = kernel15_0_r2_10 k := by decide +kernel
lemma kernel15_0_r2_11_eq : ∀ k : Fin 16, kernel15_0Expr 2 11 k = kernel15_0_r2_11 k := by decide +kernel
lemma kernel15_0_r2_12_eq : ∀ k : Fin 16, kernel15_0Expr 2 12 k = kernel15_0_r2_12 k := by decide +kernel
lemma kernel15_0_r2_13_eq : ∀ k : Fin 16, kernel15_0Expr 2 13 k = kernel15_0_r2_13 k := by decide +kernel
lemma kernel15_0_r2_14_eq : ∀ k : Fin 16, kernel15_0Expr 2 14 k = kernel15_0_r2_14 k := by decide +kernel
lemma kernel15_0_r2_15_eq : ∀ k : Fin 16, kernel15_0Expr 2 15 k = kernel15_0_r2_15 k := by decide +kernel
lemma kernel15_0_r2_eq (i k : Fin 16) : kernel15_0Expr 2 i k = kernel15_0_r2 i k := by
  fin_cases i
  · exact kernel15_0_r2_0_eq k
  · exact kernel15_0_r2_1_eq k
  · exact kernel15_0_r2_2_eq k
  · exact kernel15_0_r2_3_eq k
  · exact kernel15_0_r2_4_eq k
  · exact kernel15_0_r2_5_eq k
  · exact kernel15_0_r2_6_eq k
  · exact kernel15_0_r2_7_eq k
  · exact kernel15_0_r2_8_eq k
  · exact kernel15_0_r2_9_eq k
  · exact kernel15_0_r2_10_eq k
  · exact kernel15_0_r2_11_eq k
  · exact kernel15_0_r2_12_eq k
  · exact kernel15_0_r2_13_eq k
  · exact kernel15_0_r2_14_eq k
  · exact kernel15_0_r2_15_eq k
lemma kernel15_0_r3_0_eq : ∀ k : Fin 16, kernel15_0Expr 3 0 k = kernel15_0_r3_0 k := by decide +kernel
lemma kernel15_0_r3_1_eq : ∀ k : Fin 16, kernel15_0Expr 3 1 k = kernel15_0_r3_1 k := by decide +kernel
lemma kernel15_0_r3_2_eq : ∀ k : Fin 16, kernel15_0Expr 3 2 k = kernel15_0_r3_2 k := by decide +kernel
lemma kernel15_0_r3_3_eq : ∀ k : Fin 16, kernel15_0Expr 3 3 k = kernel15_0_r3_3 k := by decide +kernel
lemma kernel15_0_r3_4_eq : ∀ k : Fin 16, kernel15_0Expr 3 4 k = kernel15_0_r3_4 k := by decide +kernel
lemma kernel15_0_r3_5_eq : ∀ k : Fin 16, kernel15_0Expr 3 5 k = kernel15_0_r3_5 k := by decide +kernel
lemma kernel15_0_r3_6_eq : ∀ k : Fin 16, kernel15_0Expr 3 6 k = kernel15_0_r3_6 k := by decide +kernel
lemma kernel15_0_r3_7_eq : ∀ k : Fin 16, kernel15_0Expr 3 7 k = kernel15_0_r3_7 k := by decide +kernel
lemma kernel15_0_r3_8_eq : ∀ k : Fin 16, kernel15_0Expr 3 8 k = kernel15_0_r3_8 k := by decide +kernel
lemma kernel15_0_r3_9_eq : ∀ k : Fin 16, kernel15_0Expr 3 9 k = kernel15_0_r3_9 k := by decide +kernel
lemma kernel15_0_r3_10_eq : ∀ k : Fin 16, kernel15_0Expr 3 10 k = kernel15_0_r3_10 k := by decide +kernel
lemma kernel15_0_r3_11_eq : ∀ k : Fin 16, kernel15_0Expr 3 11 k = kernel15_0_r3_11 k := by decide +kernel
lemma kernel15_0_r3_12_eq : ∀ k : Fin 16, kernel15_0Expr 3 12 k = kernel15_0_r3_12 k := by decide +kernel
lemma kernel15_0_r3_13_eq : ∀ k : Fin 16, kernel15_0Expr 3 13 k = kernel15_0_r3_13 k := by decide +kernel
lemma kernel15_0_r3_14_eq : ∀ k : Fin 16, kernel15_0Expr 3 14 k = kernel15_0_r3_14 k := by decide +kernel
lemma kernel15_0_r3_15_eq : ∀ k : Fin 16, kernel15_0Expr 3 15 k = kernel15_0_r3_15 k := by decide +kernel
lemma kernel15_0_r3_eq (i k : Fin 16) : kernel15_0Expr 3 i k = kernel15_0_r3 i k := by
  fin_cases i
  · exact kernel15_0_r3_0_eq k
  · exact kernel15_0_r3_1_eq k
  · exact kernel15_0_r3_2_eq k
  · exact kernel15_0_r3_3_eq k
  · exact kernel15_0_r3_4_eq k
  · exact kernel15_0_r3_5_eq k
  · exact kernel15_0_r3_6_eq k
  · exact kernel15_0_r3_7_eq k
  · exact kernel15_0_r3_8_eq k
  · exact kernel15_0_r3_9_eq k
  · exact kernel15_0_r3_10_eq k
  · exact kernel15_0_r3_11_eq k
  · exact kernel15_0_r3_12_eq k
  · exact kernel15_0_r3_13_eq k
  · exact kernel15_0_r3_14_eq k
  · exact kernel15_0_r3_15_eq k
lemma kernel15_0_r4_0_eq : ∀ k : Fin 16, kernel15_0Expr 4 0 k = kernel15_0_r4_0 k := by decide +kernel
lemma kernel15_0_r4_1_eq : ∀ k : Fin 16, kernel15_0Expr 4 1 k = kernel15_0_r4_1 k := by decide +kernel
lemma kernel15_0_r4_2_eq : ∀ k : Fin 16, kernel15_0Expr 4 2 k = kernel15_0_r4_2 k := by decide +kernel
lemma kernel15_0_r4_3_eq : ∀ k : Fin 16, kernel15_0Expr 4 3 k = kernel15_0_r4_3 k := by decide +kernel
lemma kernel15_0_r4_4_eq : ∀ k : Fin 16, kernel15_0Expr 4 4 k = kernel15_0_r4_4 k := by decide +kernel
lemma kernel15_0_r4_5_eq : ∀ k : Fin 16, kernel15_0Expr 4 5 k = kernel15_0_r4_5 k := by decide +kernel
lemma kernel15_0_r4_6_eq : ∀ k : Fin 16, kernel15_0Expr 4 6 k = kernel15_0_r4_6 k := by decide +kernel
lemma kernel15_0_r4_7_eq : ∀ k : Fin 16, kernel15_0Expr 4 7 k = kernel15_0_r4_7 k := by decide +kernel
lemma kernel15_0_r4_8_eq : ∀ k : Fin 16, kernel15_0Expr 4 8 k = kernel15_0_r4_8 k := by decide +kernel
lemma kernel15_0_r4_9_eq : ∀ k : Fin 16, kernel15_0Expr 4 9 k = kernel15_0_r4_9 k := by decide +kernel
lemma kernel15_0_r4_10_eq : ∀ k : Fin 16, kernel15_0Expr 4 10 k = kernel15_0_r4_10 k := by decide +kernel
lemma kernel15_0_r4_11_eq : ∀ k : Fin 16, kernel15_0Expr 4 11 k = kernel15_0_r4_11 k := by decide +kernel
lemma kernel15_0_r4_12_eq : ∀ k : Fin 16, kernel15_0Expr 4 12 k = kernel15_0_r4_12 k := by decide +kernel
lemma kernel15_0_r4_13_eq : ∀ k : Fin 16, kernel15_0Expr 4 13 k = kernel15_0_r4_13 k := by decide +kernel
lemma kernel15_0_r4_14_eq : ∀ k : Fin 16, kernel15_0Expr 4 14 k = kernel15_0_r4_14 k := by decide +kernel
lemma kernel15_0_r4_15_eq : ∀ k : Fin 16, kernel15_0Expr 4 15 k = kernel15_0_r4_15 k := by decide +kernel
lemma kernel15_0_r4_eq (i k : Fin 16) : kernel15_0Expr 4 i k = kernel15_0_r4 i k := by
  fin_cases i
  · exact kernel15_0_r4_0_eq k
  · exact kernel15_0_r4_1_eq k
  · exact kernel15_0_r4_2_eq k
  · exact kernel15_0_r4_3_eq k
  · exact kernel15_0_r4_4_eq k
  · exact kernel15_0_r4_5_eq k
  · exact kernel15_0_r4_6_eq k
  · exact kernel15_0_r4_7_eq k
  · exact kernel15_0_r4_8_eq k
  · exact kernel15_0_r4_9_eq k
  · exact kernel15_0_r4_10_eq k
  · exact kernel15_0_r4_11_eq k
  · exact kernel15_0_r4_12_eq k
  · exact kernel15_0_r4_13_eq k
  · exact kernel15_0_r4_14_eq k
  · exact kernel15_0_r4_15_eq k
lemma kernel15_0_eq (j : Fin 6) (i k : Fin 16) : kernel15_0Expr j i k = kernel15_0 j i k := by
  fin_cases j
  · exact kernel15_0_r0_eq i k
  · exact kernel15_0_r1_eq i k
  · exact kernel15_0_r2_eq i k
  · exact kernel15_0_r3_eq i k
  · exact kernel15_0_r4_eq i k
  · exact kernel15_0_r5_eq_g i k
lemma kernel15_0_contains (j : Fin 6) (i k : Fin 16) :
    (kernel15_0 j i k).Contains (lambda (quadraturePoint j.val (16*i.val+k.val))*
      Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(15:ℕ))*
      (if false then Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val)) else 1)) := by
  rw [← kernel15_0_eq]
  unfold kernel15_0Expr
  have hl := (gridRows_contains_g j i k).2.1
  rw [pointLambda_eq_g] at hl
  have hh := CBox.contains_mul_g hl (trans15_contains_g j i k)
  simpa only [Bool.false_eq_true,ite_false, if_false,mul_one] using hh
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_HighFactorBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Interval bounds for the normalized Gaussian moment powers -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid
lemma momentPower_step (ell : ℕ) (t : ℂ) :
    momentPower (ell+1) t = momentPower ell t * (Complex.I*Real.pi*t)/((ell+1:ℕ):ℂ) := by
  unfold momentPower
  simp only [pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring
lemma momentPower_step_contains {a b : CBox} {t : ℂ} {ell : ℕ}
    (ha : a.Contains (momentPower ell t)) (hb : b.Contains (Complex.I*Real.pi*t)) :
    ((a.mul b).scale 1 (ell+1)).Contains (momentPower (ell+1) t) := by
  rw [momentPower_step]
  exact factor_step_contains ha hb ell
lemma momentPower_trans_step_contains (j : Fin 6) (i k : Fin 16) :
    (piI.mul (gridRows j i k).z).Contains
      (Complex.I*Real.pi*(z (quadraturePoint j.val (16*i.val+k.val)))) := by
  have hz := (gridRows_contains_g j i k).2.2.1
  rw [pointZ_eq_g] at hz
  exact CBox.contains_mul_g piI_contains_g hz
lemma momentPower_trans_contains {a b : CBox} {t : ℝ} {m ell : ℕ}
    (ha : a.Contains ((lambda t*Complex.exp (Complex.I*Real.pi*z t*m))*1))
    (hb : b.Contains (momentPower ell (z t))) :
    (a.mul b).Contains (complexTransformedFactor m 1 ell t) := by
  have hh := CBox.contains_mul_g ha hb
  simpa only [complexTransformedFactor,Complex.ofReal_one,complexLambda_ofReal_g,
    complexZ_ofReal_g,mul_one,momentPower,mul_div_assoc,Complex.ofReal_natCast] using hh
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers10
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
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower1_6_contains (j : Fin 6) (i k : Fin 16) :
    (mpower1_6 j i k).Contains (momentPower 6 (z (quadraturePoint j.val (16*i.val+k.val)))) := by
  rw [← mpower1_6_eq_g]
  exact momentPower_step_contains (mpower1_5_contains_g j i k) (momentPower_trans_step_contains j i k)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_HighRuleBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Gaussian moment bounds at the quadrature nodes and atoms -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis Numerical
lemma momentPower_trans_full {a b : CBox} {t : ℝ} {m ell : ℕ}
    (ha : a.Contains ((lambda t*Complex.exp (Complex.I*Real.pi*z t*m))*1))
    (hb : b.Contains (momentPower ell (z t))) :
    (a.mul b).Contains (fullFactor true m ell t) := by
  simpa only [fullFactor,ite_true, if_true] using momentPower_trans_contains ha hb
lemma fullFactor_step_atom_contains {a : CBox} {tr : Bool} {m : ℝ} {ell : ℕ}
    (j : Fin 7) (ha : a.Contains (fullFactor tr m ell ((j.val:ℝ)/6))) :
    ((a.mul (if tr then piI.mul (CachedData.atomPoints j).z else
      piI.mul (rcast (CachedData.atomPoints j).t))).scale 1 (ell+1)).Contains
      (fullFactor tr m (ell+1) ((j.val:ℝ)/6)) := by
  have hap : a.Contains (fullFactor tr m ell (((j.val:ℝ)/6:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using ha
  have hb : (if tr then piI.mul (CachedData.atomPoints j).z else
      piI.mul (rcast (CachedData.atomPoints j).t)).Contains
      (Complex.I*Real.pi*(if tr then z ((j.val:ℝ)/6) else (((j.val:ℝ)/6:ℝ):ℂ))) := by
    cases tr
    · simpa only [Bool.false_eq_true,ite_false, if_false] using
        CBox.contains_mul_g piI_contains_g (rcast_contains_g (CachedData.atomPoints_contains j).1)
    · have hh := (CachedData.atomPoints_contains j).2.2.1
      rw [pointZ_eq_g] at hh
      simpa only [ite_true, if_true] using CBox.contains_mul_g piI_contains_g hh
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using
    fullFactor_step_contains hap hb
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders15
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
lemma ha15_1_0_eq (j : Fin 7) : ha15_1_0 j = atomKernel15_0 j := by fin_cases j <;> decide +kernel
lemma ha15_1_0_contains (j : Fin 7) : (ha15_1_0 j).Contains (fullFactor true 15 0 ((j.val:ℝ)/6)) := by
  rw [ha15_1_0_eq]
  simpa only [fullFactor,ite_true, if_true] using atomKernel15_0_contains j
lemma ha15_1_1_eq (j : Fin 7) : ha15_1_1 j = ((ha15_1_0 j).mul (piI.mul (atomPoints j).z)).scale 1 1 := by fin_cases j <;> decide +kernel
lemma ha15_1_1_contains (j : Fin 7) : (ha15_1_1 j).Contains (fullFactor true 15 1 ((j.val:ℝ)/6)) := by
  rw [ha15_1_1_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha15_1_0 j) true 15 0 j (ha15_1_0_contains j)
lemma ha15_1_2_eq (j : Fin 7) : ha15_1_2 j = ((ha15_1_1 j).mul (piI.mul (atomPoints j).z)).scale 1 2 := by fin_cases j <;> decide +kernel
lemma ha15_1_2_contains (j : Fin 7) : (ha15_1_2 j).Contains (fullFactor true 15 2 ((j.val:ℝ)/6)) := by
  rw [ha15_1_2_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha15_1_1 j) true 15 1 j (ha15_1_1_contains j)
lemma ha15_1_3_eq (j : Fin 7) : ha15_1_3 j = ((ha15_1_2 j).mul (piI.mul (atomPoints j).z)).scale 1 3 := by fin_cases j <;> decide +kernel
lemma ha15_1_3_contains (j : Fin 7) : (ha15_1_3 j).Contains (fullFactor true 15 3 ((j.val:ℝ)/6)) := by
  rw [ha15_1_3_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha15_1_2 j) true 15 2 j (ha15_1_2_contains j)
lemma ha15_1_4_eq (j : Fin 7) : ha15_1_4 j = ((ha15_1_3 j).mul (piI.mul (atomPoints j).z)).scale 1 4 := by fin_cases j <;> decide +kernel
lemma ha15_1_4_contains (j : Fin 7) : (ha15_1_4 j).Contains (fullFactor true 15 4 ((j.val:ℝ)/6)) := by
  rw [ha15_1_4_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha15_1_3 j) true 15 3 j (ha15_1_3_contains j)
lemma ha15_1_5_eq (j : Fin 7) : ha15_1_5 j = ((ha15_1_4 j).mul (piI.mul (atomPoints j).z)).scale 1 5 := by fin_cases j <;> decide +kernel
lemma ha15_1_5_contains (j : Fin 7) : (ha15_1_5 j).Contains (fullFactor true 15 5 ((j.val:ℝ)/6)) := by
  rw [ha15_1_5_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha15_1_4 j) true 15 4 j (ha15_1_4_contains j)
lemma hk15_1_6_contains (j : Fin 6) (i k : Fin 16) :
    (hk15_1_6 j i k).Contains (fullFactor true 15 6 (quadraturePoint j.val (16*i.val+k.val))) := by
  simpa only [hk15_1_6,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using @momentPower_trans_full (kernel15_0 j i k) (mpower1_6 j i k) (quadraturePoint j.val (16*i.val+k.val)) 15 6 (kernel15_0_contains j i k) (mpower1_6_contains j i k)
lemma ha15_1_6_eq (j : Fin 7) : ha15_1_6 j = ((ha15_1_5 j).mul (piI.mul (atomPoints j).z)).scale 1 6 := by fin_cases j <;> decide +kernel
lemma ha15_1_6_contains (j : Fin 7) : (ha15_1_6 j).Contains (fullFactor true 15 6 ((j.val:ℝ)/6)) := by
  rw [ha15_1_6_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha15_1_5 j) true 15 5 j (ha15_1_5_contains j)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock15_10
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
namespace hm15_1_1_6
lemma checked : cachedMomentRuleBox density1 hk15_1_6 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq_g]
  decide +kernel
lemma contains : ans.Contains (fullMomentRule true true 15 6) := by
  rw [← checked]
  exact @cached_density_rule_contains_g density1 hk15_1_6 (tableDensity true) (fullFactor true 15 6) density1_contains_g hk15_1_6_contains
lemma atomChecked : tableAtomBox true ha15_1_6 = atomAnswer := by decide +kernel
lemma atomContains : atomAnswer.Contains (fullMomentAtom true true 15 6) := by
  rw [← atomChecked]
  exact @fullAtomBox_contains true true ha15_1_6 15 6 ha15_1_6_contains
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma realContains : realAnswer.Contains (fullMoment true true 15 6) := by
  rw [← realChecked]
  exact fullMoment_contains atomContains contains (by norm_num) (by norm_num)
end hm15_1_1_6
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
namespace N0_right
lemma t4_checked : ((hm15_0_0_6.realAnswer).add hm15_1_1_6.realAnswer).scale (-1) 16=t4 := by decide +kernel
lemma t4_contains_g_oai : t4.Contains (sourcePower false 15 (1/2) 2 4) := by
  rw [← t4_checked]
  convert RBox.contains_scale_g (RBox.contains_add_g hm15_0_0_6.realContains_g hm15_1_1_6.realContains) (-1) 16 (by norm_num) using 1
  all_goals try with_reducible_and_instances rfl
  norm_num [sourcePower,normalizedH]
end N0_right
end SharpPlanar.Bernstein15

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.Bernstein15.N0_right.t4_contains_g_oai := @OAI.SharpPlanar.Bernstein15.N0_right.t4_contains_g_oai
