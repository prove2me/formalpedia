-- Prove2me | solution 1 for Hlawka290.bridge_double_small_194_262_299_314_315_322
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:57:37.679484+00:00
-- url     : https://prove2.me/submissions/d041b0bd-583f-4c53-a812-d196b16ec78d

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module

set_option Elab.async false

section
/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

end HlawkaSchatten.DiagonalCutoff12

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

end Deficit

end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction

end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section

end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section

end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section

end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

theorem rational_nat_power_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : decide (a^m*d^n ≤ c^n*b^m) = true) :
    ((a:ℝ)/(b:ℝ))^m ≤ ((c:ℝ)/(d:ℝ))^n := by
  have hB : (0:ℝ) < b := by exact_mod_cast hb
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_pow,div_pow,(div_le_div_iff₀ (pow_pos hB m) (pow_pos hD n))]
  exact_mod_cast (of_decide_eq_true h)

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4
end

section
open HlawkaSchatten HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open scoped BigOperators

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

namespace HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup194_262_299_314_315_322Cell0

private theorem full_chart_cap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (3 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (51984209979/200000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (14586281633/80000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (251984209979/200000000000 : ℝ) ^ (3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x := (251984209979/200000000000 : ℝ)) (X := (2:ℝ)) (by norm_num)
      3 1 (by norm_num) (by norm_num))
  have h2 : (3:ℝ) ≤ (576899828123/400000000000 : ℝ) ^ (3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x := (576899828123/400000000000 : ℝ)) (X := (3:ℝ)) (by norm_num)
      3 1 (by norm_num) (by norm_num))
  have hpa₀ : 0 < (3 : ℝ) := by norm_num
  have hp₀ := zero_lt_one.trans_le hp
  have powerCap (x y : ℝ) (hX : 1≤x) (hY : 0≤y) (bound : x≤y^(3 : ℝ)) :
      x^(1/p)≤y := by
    calc
      _≤x^(1/(3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX (one_div_le_one_div_of_le hpa₀ hpa)
      _≤(y^(3 : ℝ))^(1/(3 : ℝ)) := Real.rpow_le_rpow (zero_le_one.trans hX) bound (by positivity)
      _=y := by rw [←Real.rpow_mul hY,show (3 : ℝ)*(1/(3 : ℝ))=1 by norm_num,Real.rpow_one]
  let e₁ : Fin 3 → ℝ := ![1,0,0]
  let e₂ : Fin 3 → ℝ := ![1,1,0]
  let e₃ : Fin 3 → ℝ := ![1,1,1]
  have oneNorm : lpNorm p e₁=1 := by
    norm_num [lpNorm,e₁,Fin.sum_univ_three,Matrix.cons_val_two,Real.norm_eq_abs,Real.zero_rpow hp₀.ne']
  have twoNorm : lpNorm p e₂≤(251984209979/200000000000 : ℝ) := by
    rw [show lpNorm p e₂=(2:ℝ)^(1/p) by
      norm_num [lpNorm,e₂,Fin.sum_univ_three,Matrix.cons_val_two,Real.norm_eq_abs,Real.zero_rpow hp₀.ne']]
    exact powerCap _ _ (by norm_num) (by norm_num) h1
  have threeNorm : lpNorm p e₃≤(576899828123/400000000000 : ℝ) := by
    rw [show lpNorm p e₃=(3:ℝ)^(1/p) by
      norm_num [lpNorm,e₃,Fin.sum_univ_three,Matrix.cons_val_two,Real.norm_eq_abs]]
    exact powerCap _ _ (by norm_num) (by norm_num) h2
  let x := signedPair X signs i (orders i 0)
  let y := signedPair X signs i (orders i 1)
  let z := signedPair X signs i (orders i 2)
  obtain ⟨hz,hzy,hyx⟩ := hx.ordered i
  have eq : (![x,y,z] : Fin 3 → ℝ)=(x-y) • e₁+(y-z) • e₂+z • e₃ := by
    funext j
    fin_cases j <;> norm_num [e₁,e₂,e₃,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  have signedNorm : lpNorm p (pair X i)=lpNorm p (![x,y,z] : Fin 3 → ℝ) := by
    rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
      (i := orders i 0) (j := orders i 1) (k := orders i 2)
      ((hx.permutation i).1.ne (by decide)) ((hx.permutation i).1.ne (by decide))
      ((hx.permutation i).1.ne (by decide))]
    simp [x,y,z,lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,abs_signedPair]
  rw [signedNorm,eq]
  have triangle := lpNorm_add hp ((x-y) • e₁+(y-z) • e₂) (z • e₃)
  have first := lpNorm_add hp ((x-y) • e₁) ((y-z) • e₂)
  have firstGap : 0≤x-y := sub_nonneg.mpr hyx
  have secondGap : 0≤y-z := sub_nonneg.mpr hzy
  have last : 0≤z := hz
  simp only [lpNorm_smul hp₀,abs_of_nonneg firstGap,abs_of_nonneg secondGap,abs_of_nonneg last,oneNorm,mul_one]
    at triangle first
  change _≤x+(51984209979/200000000000 : ℝ)*y+(14586281633/80000000000 : ℝ)*z
  linarith only [triangle,first,mul_le_mul_of_nonneg_left twoNorm secondGap,mul_le_mul_of_nonneg_left threeNorm last]

private theorem chart_vertex_0 : lpNorm (3 : ℝ) ![1,(0 : ℝ),(0 : ℝ)] ≤ (10000000000001/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(3 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(0 : ℝ)) (X:=(1/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (0 : ℝ)^(3 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(0 : ℝ)) (X:=(1/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (5000000000001/5000000000000 : ℝ) ≤ (10000000000001/10000000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(10000000000001/10000000000000 : ℝ)) (X:=(5000000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 5000000000001 5000000000000 10000000000001 10000000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_vertex_1 : lpNorm (3 : ℝ) ![1,(1 : ℝ),(0 : ℝ)] ≤ (251984209979/200000000000 : ℝ) := by
  have hb : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1 : ℝ)) (X:=(10000000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (0 : ℝ)^(3 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(0 : ℝ)) (X:=(1/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (10000000000001/5000000000000 : ℝ) ≤ (251984209979/200000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(251984209979/200000000000 : ℝ)) (X:=(10000000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 10000000000001 5000000000000 251984209979 200000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_vertex_2 : lpNorm (3 : ℝ) ![1,(1 : ℝ),(1 : ℝ)] ≤ (576899828123/400000000000 : ℝ) := by
  have hb : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1 : ℝ)) (X:=(10000000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1 : ℝ)) (X:=(10000000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (15000000000001/5000000000000 : ℝ) ≤ (576899828123/400000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(576899828123/400000000000 : ℝ)) (X:=(15000000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 15000000000001 5000000000000 576899828123 400000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_rectangle_0 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000000001/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(2599210498949/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+(14586281633/80000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  refine HlawkaSchatten.MiddlePrimal.chart_clipped_rectangle_cap
    (l:=(0 : ℝ)) (u:=(1 : ℝ)) (l':=(0 : ℝ)) (u':=(1 : ℝ))
    (by norm_num : 1≤(3 : ℝ)) hpa ?_ ?_ ?_ hx i hM hL hU hV hW
  · constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_0
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_1
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_0
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2

private theorem chart_vertex_3 : lpNorm (3 : ℝ) ![1,(1/2 : ℝ),(0 : ℝ)] ≤ (10400419115261/10000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1/2 : ℝ)) (X:=(1250000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 2 1250000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (0 : ℝ)^(3 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(0 : ℝ)) (X:=(1/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (5625000000001/5000000000000 : ℝ) ≤ (10400419115261/10000000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(10400419115261/10000000000000 : ℝ)) (X:=(5625000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 5625000000001 5000000000000 10400419115261 10000000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_vertex_4 : lpNorm (3 : ℝ) ![1,(1/2 : ℝ),(1/2 : ℝ)] ≤ (10772173450161/10000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1/2 : ℝ)) (X:=(1250000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 2 1250000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1/2 : ℝ)) (X:=(1250000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 2 1250000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (6250000000001/5000000000000 : ℝ) ≤ (10772173450161/10000000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(10772173450161/10000000000000 : ℝ)) (X:=(6250000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 6250000000001 5000000000000 10772173450161 10000000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_rectangle_1 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000000001/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(20020955763/250000000000 : ℝ)*signedPair X signs i (orders i 1)+(3717543349/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  refine HlawkaSchatten.MiddlePrimal.chart_clipped_rectangle_cap
    (l:=(0 : ℝ)) (u:=(1/2 : ℝ)) (l':=(0 : ℝ)) (u':=(1 : ℝ))
    (by norm_num : 1≤(3 : ℝ)) hpa ?_ ?_ ?_ hx i hM hL hU hV hW
  · constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_0
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_3
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_0
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_4
  · intro possible
    norm_num at possible

private theorem chart_vertex_5 : lpNorm (3 : ℝ) ![1,(1/2 : ℝ),(1/2 : ℝ)] ≤ (22624123434647/20000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1/2 : ℝ)) (X:=(1250000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 2 1250000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1/2 : ℝ)) (X:=(1250000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 2 1250000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (6250000000001/5000000000000 : ℝ) ≤ (22624123434647/20000000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(22624123434647/20000000000000 : ℝ)) (X:=(6250000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 6250000000001 5000000000000 22624123434647 20000000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_rectangle_2 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/2 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (2050406932893/2500000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(2198791383689/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+(14586281633/80000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  refine HlawkaSchatten.MiddlePrimal.chart_clipped_rectangle_cap
    (l:=(1/2 : ℝ)) (u:=(1 : ℝ)) (l':=(0 : ℝ)) (u':=(1 : ℝ))
    (by norm_num : 1≤(3 : ℝ)) hpa ?_ ?_ ?_ hx i hM hL hU hV hW
  · constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_3
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_1
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_5
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2

private theorem chart_vertex_6 : lpNorm (3 : ℝ) ![1,(1 : ℝ),(0 : ℝ)] ≤ (547159481331/400000000000 : ℝ) := by
  have hb : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1 : ℝ)) (X:=(10000000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (0 : ℝ)^(3 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(0 : ℝ)) (X:=(1/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (10000000000001/5000000000000 : ℝ) ≤ (547159481331/400000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(547159481331/400000000000 : ℝ)) (X:=(10000000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 10000000000001 5000000000000 547159481331 400000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_rectangle_3 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/2 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (7121851197247/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(1639283959007/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+(3717543349/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  refine HlawkaSchatten.MiddlePrimal.chart_clipped_rectangle_cap
    (l:=(1/2 : ℝ)) (u:=(1 : ℝ)) (l':=(0 : ℝ)) (u':=(1 : ℝ))
    (by norm_num : 1≤(3 : ℝ)) hpa ?_ ?_ ?_ hx i hM hL hU hV hW
  · constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_3
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_4
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2

private theorem chart_vertex_7 : lpNorm (3 : ℝ) ![1,(1 : ℝ),(0 : ℝ)] ≤ (14168469006263/10000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1 : ℝ)) (X:=(10000000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (0 : ℝ)^(3 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(0 : ℝ)) (X:=(1/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (10000000000001/5000000000000 : ℝ) ≤ (14168469006263/10000000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(14168469006263/10000000000000 : ℝ)) (X:=(10000000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 10000000000001 5000000000000 14168469006263 10000000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_vertex_8 : lpNorm (3 : ℝ) ![1,(1 : ℝ),(1/2 : ℝ)] ≤ (3214101988323/2500000000000 : ℝ) := by
  have hb : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1 : ℝ)) (X:=(10000000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1/2 : ℝ)) (X:=(1250000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 2 1250000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (10625000000001/5000000000000 : ℝ) ≤ (3214101988323/2500000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(3214101988323/2500000000000 : ℝ)) (X:=(10625000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 10625000000001 5000000000000 3214101988323 2500000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_rectangle_4 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000000001/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(2084234503131/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+(-1312061052971/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  refine HlawkaSchatten.MiddlePrimal.chart_clipped_rectangle_cap
    (l:=(0 : ℝ)) (u:=(1 : ℝ)) (l':=(0 : ℝ)) (u':=(1/2 : ℝ))
    (by norm_num : 1≤(3 : ℝ)) hpa ?_ ?_ ?_ hx i hM hL hU hV hW
  · constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_0
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_7
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_0
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_4
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_4
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_8

private theorem chart_rectangle_5 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/2 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (7121851197247/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(2084234503131/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+(1566087749783/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  refine HlawkaSchatten.MiddlePrimal.chart_clipped_rectangle_cap
    (l:=(0 : ℝ)) (u:=(1 : ℝ)) (l':=(1/2 : ℝ)) (u':=(1 : ℝ))
    (by norm_num : 1≤(3 : ℝ)) hpa ?_ ?_ ?_ hx i hM hL hU hV hW
  · constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_4
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_8
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_4
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_2

theorem exclude300DoubleSmall322WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (15046969/100000000 : ℝ)*(X 2 0)+(22888731/25000000 : ℝ)*(X 2 1)+(15046969/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(15046969/100000000 : ℝ),(22888731/25000000 : ℝ),(15046969/100000000 : ℝ)] ![(610601808601/10000000000000 : ℝ),(8778794846217/10000000000000 : ℝ),(610601808601/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(15046969/100000000 : ℝ)|^31≤(610601808601/10000000000000 : ℝ)^21
          rw [show |(15046969/100000000 : ℝ)|=(15046969/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15046969 100000000 610601808601 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(22888731/25000000 : ℝ)|^31≤(8778794846217/10000000000000 : ℝ)^21
          rw [show |(22888731/25000000 : ℝ)|=(22888731/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 22888731 25000000 8778794846217 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(15046969/100000000 : ℝ)|^31≤(610601808601/10000000000000 : ℝ)^21
          rw [show |(15046969/100000000 : ℝ)|=(15046969/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15046969 100000000 610601808601 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-63495909/100000000 : ℝ)*(X 0 0)+(-39097333/100000000 : ℝ)*(X 0 1)+(-18937329/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-63495909/100000000 : ℝ),(-39097333/100000000 : ℝ),(-18937329/50000000 : ℝ)] ![(102292817999/200000000000 : ℝ),(99998036787/400000000000 : ℝ),(477081297557/2000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-63495909/100000000 : ℝ)|^31≤(102292817999/200000000000 : ℝ)^21
          rw [show |(-63495909/100000000 : ℝ)|=(63495909/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 63495909 100000000 102292817999 200000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-39097333/100000000 : ℝ)|^31≤(99998036787/400000000000 : ℝ)^21
          rw [show |(-39097333/100000000 : ℝ)|=(39097333/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 39097333 100000000 99998036787 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-18937329/50000000 : ℝ)|^31≤(477081297557/2000000000000 : ℝ)^21
          rw [show |(-18937329/50000000 : ℝ)|=(18937329/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 18937329 50000000 477081297557 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-3450671/50000000 : ℝ)*(X 2 0)+(2742057/4000000 : ℝ)*(X 2 1)+(27239937/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-3450671/50000000 : ℝ),(2742057/4000000 : ℝ),(27239937/50000000 : ℝ)] ![(19321674599/1000000000000 : ℝ),(5727025276659/10000000000000 : ℝ),(2039878210921/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-3450671/50000000 : ℝ)|^31≤(19321674599/1000000000000 : ℝ)^21
          rw [show |(-3450671/50000000 : ℝ)|=(3450671/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3450671 50000000 19321674599 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2742057/4000000 : ℝ)|^31≤(5727025276659/10000000000000 : ℝ)^21
          rw [show |(2742057/4000000 : ℝ)|=(2742057/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2742057 4000000 5727025276659 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(27239937/50000000 : ℝ)|^31≤(2039878210921/5000000000000 : ℝ)^21
          rw [show |(27239937/50000000 : ℝ)|=(27239937/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 27239937 50000000 2039878210921 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (-54838031/100000000 : ℝ)*(X 0 0)+(-24187277/50000000 : ℝ)*(X 0 1)+(-38644961/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-54838031/100000000 : ℝ),(-24187277/50000000 : ℝ),(-38644961/100000000 : ℝ)] ![(411941092023/1000000000000 : ℝ),(1711609092733/5000000000000 : ℝ),(19198197823/78125000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-54838031/100000000 : ℝ)|^31≤(411941092023/1000000000000 : ℝ)^21
          rw [show |(-54838031/100000000 : ℝ)|=(54838031/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 54838031 100000000 411941092023 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-24187277/50000000 : ℝ)|^31≤(1711609092733/5000000000000 : ℝ)^21
          rw [show |(-24187277/50000000 : ℝ)|=(24187277/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 24187277 50000000 1711609092733 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-38644961/100000000 : ℝ)|^31≤(19198197823/78125000000 : ℝ)^21
          rw [show |(-38644961/100000000 : ℝ)|=(38644961/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 38644961 100000000 19198197823 78125000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h121 : (-50101241/100000000 : ℝ)*(X 0 0)+(-53168041/100000000 : ℝ)*(X 0 1)+(-38665617/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-50101241/100000000 : ℝ),(-53168041/100000000 : ℝ),(-38665617/100000000 : ℝ)] ![(3605115555373/10000000000000 : ℝ),(1967787147907/5000000000000 : ℝ),(2459308516171/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-50101241/100000000 : ℝ)|^31≤(3605115555373/10000000000000 : ℝ)^21
          rw [show |(-50101241/100000000 : ℝ)|=(50101241/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 50101241 100000000 3605115555373 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-53168041/100000000 : ℝ)|^31≤(1967787147907/5000000000000 : ℝ)^21
          rw [show |(-53168041/100000000 : ℝ)|=(53168041/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 53168041 100000000 1967787147907 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-38665617/100000000 : ℝ)|^31≤(2459308516171/10000000000000 : ℝ)^21
          rw [show |(-38665617/100000000 : ℝ)|=(38665617/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 38665617 100000000 2459308516171 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h124 : (-13590163/25000000 : ℝ)*(X 0 0)+(-3056249/6250000 : ℝ)*(X 0 1)+(-4827687/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-13590163/25000000 : ℝ),(-3056249/6250000 : ℝ),(-4827687/12500000 : ℝ)] ![(127080745373/312500000000 : ℝ),(869561885777/2500000000000 : ℝ),(1227583507527/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-13590163/25000000 : ℝ)|^31≤(127080745373/312500000000 : ℝ)^21
          rw [show |(-13590163/25000000 : ℝ)|=(13590163/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13590163 25000000 127080745373 312500000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3056249/6250000 : ℝ)|^31≤(869561885777/2500000000000 : ℝ)^21
          rw [show |(-3056249/6250000 : ℝ)|=(3056249/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3056249 6250000 869561885777 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4827687/12500000 : ℝ)|^31≤(1227583507527/5000000000000 : ℝ)^21
          rw [show |(-4827687/12500000 : ℝ)|=(4827687/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4827687 12500000 1227583507527 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h131 : (96380289/100000000 : ℝ)*(X 1 0)+(-3013991/25000000 : ℝ)*(X 1 1)+(4096713/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(96380289/100000000 : ℝ),(-3013991/25000000 : ℝ),(4096713/100000000 : ℝ)] ![(4735148171403/5000000000000 : ℝ),(440229415311/10000000000000 : ℝ),(44736351639/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(96380289/100000000 : ℝ)|^31≤(4735148171403/5000000000000 : ℝ)^21
          rw [show |(96380289/100000000 : ℝ)|=(96380289/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 96380289 100000000 4735148171403 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3013991/25000000 : ℝ)|^31≤(440229415311/10000000000000 : ℝ)^21
          rw [show |(-3013991/25000000 : ℝ)|=(3013991/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3013991 25000000 440229415311 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4096713/100000000 : ℝ)|^31≤(44736351639/5000000000000 : ℝ)^21
          rw [show |(4096713/100000000 : ℝ)|=(4096713/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4096713 100000000 44736351639 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h132 : (-673419/12500000 : ℝ)*(X 2 0)+(43708619/50000000 : ℝ)*(X 2 1)+(-7426269/25000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-673419/12500000 : ℝ),(43708619/50000000 : ℝ),(-7426269/25000000 : ℝ)] ![(67025240631/5000000000000 : ℝ),(4099738637619/5000000000000 : ℝ),(208308823241/1250000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-673419/12500000 : ℝ)|^31≤(67025240631/5000000000000 : ℝ)^21
          rw [show |(-673419/12500000 : ℝ)|=(673419/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 673419 12500000 67025240631 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(43708619/50000000 : ℝ)|^31≤(4099738637619/5000000000000 : ℝ)^21
          rw [show |(43708619/50000000 : ℝ)|=(43708619/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 43708619 50000000 4099738637619 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-7426269/25000000 : ℝ)|^31≤(208308823241/1250000000000 : ℝ)^21
          rw [show |(-7426269/25000000 : ℝ)|=(7426269/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7426269 25000000 208308823241 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h134 : (96884123/100000000 : ℝ)*(X 1 0)+(-11615579/100000000 : ℝ)*(X 1 1)+(591951/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(96884123/100000000 : ℝ),(-11615579/100000000 : ℝ),(591951/25000000 : ℝ)] ![(9543468344457/10000000000000 : ℝ),(52087347167/1250000000000 : ℝ),(39831318107/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(96884123/100000000 : ℝ)|^31≤(9543468344457/10000000000000 : ℝ)^21
          rw [show |(96884123/100000000 : ℝ)|=(96884123/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 96884123 100000000 9543468344457 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-11615579/100000000 : ℝ)|^31≤(52087347167/1250000000000 : ℝ)^21
          rw [show |(-11615579/100000000 : ℝ)|=(11615579/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11615579 100000000 52087347167 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(591951/25000000 : ℝ)|^31≤(39831318107/10000000000000 : ℝ)^21
          rw [show |(591951/25000000 : ℝ)|=(591951/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 591951 25000000 39831318107 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h135 : (2534737/50000000 : ℝ)*(X 2 0)+(4661061/5000000 : ℝ)*(X 2 1)+(-4750723/25000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2534737/50000000 : ℝ),(4661061/5000000 : ℝ),(-4750723/25000000 : ℝ)] ![(24508038977/2000000000000 : ℝ),(1126958763251/1250000000000 : ℝ),(861788133443/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2534737/50000000 : ℝ)|^31≤(24508038977/2000000000000 : ℝ)^21
          rw [show |(2534737/50000000 : ℝ)|=(2534737/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2534737 50000000 24508038977 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4661061/5000000 : ℝ)|^31≤(1126958763251/1250000000000 : ℝ)^21
          rw [show |(4661061/5000000 : ℝ)|=(4661061/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4661061 5000000 1126958763251 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4750723/25000000 : ℝ)|^31≤(861788133443/10000000000000 : ℝ)^21
          rw [show |(-4750723/25000000 : ℝ)|=(4750723/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4750723 25000000 861788133443 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  by_cases hcut0 : U2 ≤ (1/2 : ℝ)*M2
  · have u0 : (-1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hL0
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(2599210498949/10000000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(2599210498949/10000000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u12 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 1 0) ≤ 0 := by
      have hh := hL5
      simp only [M2,U2,V2,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (3717543349/50000000000 : ℝ)*(X 0 0)+(10000000000001/10000000000000 : ℝ)*(X 0 1)+(20020955763/250000000000 : ℝ)*(X 0 2)+(3717543349/50000000000 : ℝ)*(X 1 0)+(10000000000001/10000000000000 : ℝ)*(X 1 1)+(20020955763/250000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_1 hpa X orders signs hx 2 hM2
        hL4 hcut0 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (824388936944773311/250000000000000000 : ℝ) := by
      linear_combination (33828327/50000000 : ℝ)*u0+(12043739/100000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(27331/25000 : ℝ)*u9+(436699/3125000 : ℝ)*u12+(27331/25000 : ℝ)*u14+(1 : ℝ)*h34+(25199041/100000000 : ℝ)*h81+(5118271/25000000 : ℝ)*h98+(4679623/25000000 : ℝ)*h107+(6596529/20000000 : ℝ)*h121+(176935877/100000000 : ℝ)*h124+(54959261/50000000 : ℝ)*h131+(43363189/100000000 : ℝ)*h132+(46082249/100000000 : ℝ)*h135+(54959261/50000000 : ℝ)*f.sum+(796262547/125000000000000000 : ℝ)*((hB.1 0 0).2)+(1014607381/250000000000000000 : ℝ)*((hB.1 0 1).1)+(150303343/125000000000000000 : ℝ)*((hB.1 0 2).2)+(1625402081/250000000000000000 : ℝ)*((hB.1 1 0).2)+(187719497/62500000000000000 : ℝ)*((hB.1 1 1).2)+(42971279/50000000000000000 : ℝ)*((hB.1 1 2).1)+(90749/5000000000000000 : ℝ)*((hB.1 2 0).1)+(200779653/125000000000000000 : ℝ)*((hB.1 2 1).1)+(176244007/31250000000000000 : ℝ)*((hB.1 2 2).2)
    linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M2 ≤ U2 := (lt_of_not_ge hcut0).le
    have u0 : (-1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hL0
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(2599210498949/10000000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(2599210498949/10000000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u15 : (14586281633/80000000000 : ℝ)*(X 0 0)+(2050406932893/2500000000000 : ℝ)*(X 0 1)+(2198791383689/5000000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(2050406932893/2500000000000 : ℝ)*(X 1 1)+(2198791383689/5000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1762707553101998743677/500000000000000000000 : ℝ) := by
      linear_combination (26956309/50000000 : ℝ)*u0+(29638521/100000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(99140559/100000000 : ℝ)*u9+(27331/25000 : ℝ)*u15+(31071587/100000000 : ℝ)*h0+(131071587/100000000 : ℝ)*h34+(10183441/100000000 : ℝ)*h61+(28208707/100000000 : ℝ)*h68+(31013/390625 : ℝ)*h81+(14384369/20000000 : ℝ)*h114+(30970619/100000000 : ℝ)*h115+(9253509/100000000 : ℝ)*h117+(90638161/50000000 : ℝ)*h118+(63150089/100000000 : ℝ)*h134+(16235071/20000000 : ℝ)*f.sum+(4545895340559/1000000000000000000000 : ℝ)*((hB.1 0 0).1)+(10422459471/8000000000000000000 : ℝ)*((hB.1 0 1).1)+(626630844491/1000000000000000000000 : ℝ)*((hB.1 0 2).1)+(167336719/250000000000000000 : ℝ)*((hB.1 1 0).1)+(403047031/125000000000000000 : ℝ)*((hB.1 1 1).2)+(34631643/250000000000000000 : ℝ)*((hB.1 1 2).1)+(4182862516559/1000000000000000000000 : ℝ)*((hB.1 2 0).1)+(48977666961/8000000000000000000 : ℝ)*((hB.1 2 1).2)+(2179721627509/1000000000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).1)+(1/100000000 : ℝ)*((hB.2.1 2).1)
    linarith only [result,f.failure]

theorem exclude300DoubleSmall194WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(51984209979/200000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (-55693853/100000000 : ℝ)*(X 0 0)+(-9652487/25000000 : ℝ)*(X 0 1)+(-23745147/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-55693853/100000000 : ℝ),(-9652487/25000000 : ℝ),(-23745147/50000000 : ℝ)] ![(2107332711463/5000000000000 : ℝ),(490816682409/2000000000000 : ℝ),(1665624790017/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-55693853/100000000 : ℝ)|^31≤(2107332711463/5000000000000 : ℝ)^21
          rw [show |(-55693853/100000000 : ℝ)|=(55693853/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 55693853 100000000 2107332711463 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-9652487/25000000 : ℝ)|^31≤(490816682409/2000000000000 : ℝ)^21
          rw [show |(-9652487/25000000 : ℝ)|=(9652487/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9652487 25000000 490816682409 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-23745147/50000000 : ℝ)|^31≤(1665624790017/5000000000000 : ℝ)^21
          rw [show |(-23745147/50000000 : ℝ)|=(23745147/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 23745147 50000000 1665624790017 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (12409609/20000000 : ℝ)*(X 2 0)+(4803393/100000000 : ℝ)*(X 2 1)+(12409609/20000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(12409609/20000000 : ℝ),(4803393/100000000 : ℝ),(12409609/20000000 : ℝ)] ![(988683290699/2000000000000 : ℝ),(56582729943/5000000000000 : ℝ),(988683290699/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(12409609/20000000 : ℝ)|^31≤(988683290699/2000000000000 : ℝ)^21
          rw [show |(12409609/20000000 : ℝ)|=(12409609/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12409609 20000000 988683290699 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4803393/100000000 : ℝ)|^31≤(56582729943/5000000000000 : ℝ)^21
          rw [show |(4803393/100000000 : ℝ)|=(4803393/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4803393 100000000 56582729943 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(12409609/20000000 : ℝ)|^31≤(988683290699/2000000000000 : ℝ)^21
          rw [show |(12409609/20000000 : ℝ)|=(12409609/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12409609 20000000 988683290699 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h123 : (-13580209/25000000 : ℝ)*(X 0 0)+(-38692819/100000000 : ℝ)*(X 0 1)+(-24439039/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-13580209/25000000 : ℝ),(-38692819/100000000 : ℝ),(-24439039/50000000 : ℝ)] ![(507773466733/1250000000000 : ℝ),(2461863005163/10000000000000 : ℝ),(3475947632671/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-13580209/25000000 : ℝ)|^31≤(507773466733/1250000000000 : ℝ)^21
          rw [show |(-13580209/25000000 : ℝ)|=(13580209/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13580209 25000000 507773466733 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-38692819/100000000 : ℝ)|^31≤(2461863005163/10000000000000 : ℝ)^21
          rw [show |(-38692819/100000000 : ℝ)|=(38692819/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 38692819 100000000 2461863005163 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-24439039/50000000 : ℝ)|^31≤(3475947632671/10000000000000 : ℝ)^21
          rw [show |(-24439039/50000000 : ℝ)|=(24439039/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 24439039 50000000 3475947632671 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h125 : (144277/12500000 : ℝ)*(X 2 0)+(-9416733/25000000 : ℝ)*(X 2 1)+(83183553/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(144277/12500000 : ℝ),(-9416733/25000000 : ℝ),(83183553/100000000 : ℝ)] ![(13790075919/10000000000000 : ℝ),(4732237713/20000000000 : ℝ),(3810044724491/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(144277/12500000 : ℝ)|^31≤(13790075919/10000000000000 : ℝ)^21
          rw [show |(144277/12500000 : ℝ)|=(144277/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 144277 12500000 13790075919 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-9416733/25000000 : ℝ)|^31≤(4732237713/20000000000 : ℝ)^21
          rw [show |(-9416733/25000000 : ℝ)|=(9416733/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9416733 25000000 4732237713 20000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(83183553/100000000 : ℝ)|^31≤(3810044724491/5000000000000 : ℝ)^21
          rw [show |(83183553/100000000 : ℝ)|=(83183553/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 83183553 100000000 3810044724491 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h127 : (95491673/100000000 : ℝ)*(X 1 0)+(28861/1000000 : ℝ)*(X 1 1)+(-14952703/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(95491673/100000000 : ℝ),(28861/1000000 : ℝ),(-14952703/100000000 : ℝ)] ![(9341685995109/10000000000000 : ℝ),(53349003931/10000000000000 : ℝ),(604963387041/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(95491673/100000000 : ℝ)|^31≤(9341685995109/10000000000000 : ℝ)^21
          rw [show |(95491673/100000000 : ℝ)|=(95491673/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 95491673 100000000 9341685995109 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(28861/1000000 : ℝ)|^31≤(53349003931/10000000000000 : ℝ)^21
          rw [show |(28861/1000000 : ℝ)|=(28861/1000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 28861 1000000 53349003931 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-14952703/100000000 : ℝ)|^31≤(604963387041/10000000000000 : ℝ)^21
          rw [show |(-14952703/100000000 : ℝ)|=(14952703/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 14952703 100000000 604963387041 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h128 : (-2404213/25000000 : ℝ)*(X 2 0)+(-4459047/25000000 : ℝ)*(X 2 1)+(46204079/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-2404213/25000000 : ℝ),(-4459047/25000000 : ℝ),(46204079/50000000 : ℝ)] ![(63065652863/2000000000000 : ℝ),(196209130197/2500000000000 : ℝ),(8899833692063/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-2404213/25000000 : ℝ)|^31≤(63065652863/2000000000000 : ℝ)^21
          rw [show |(-2404213/25000000 : ℝ)|=(2404213/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2404213 25000000 63065652863 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4459047/25000000 : ℝ)|^31≤(196209130197/2500000000000 : ℝ)^21
          rw [show |(-4459047/25000000 : ℝ)|=(4459047/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4459047 25000000 196209130197 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(46204079/50000000 : ℝ)|^31≤(8899833692063/10000000000000 : ℝ)^21
          rw [show |(46204079/50000000 : ℝ)|=(46204079/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 46204079 50000000 8899833692063 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h131 : (45413/50000000 : ℝ)*(X 2 0)+(-17345583/100000000 : ℝ)*(X 2 1)+(94831431/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(45413/50000000 : ℝ),(-17345583/100000000 : ℝ),(94831431/100000000 : ℝ)] ![(80849783/2500000000000 : ℝ),(7531784789/100000000000 : ℝ),(1849299305023/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(45413/50000000 : ℝ)|^31≤(80849783/2500000000000 : ℝ)^21
          rw [show |(45413/50000000 : ℝ)|=(45413/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 45413 50000000 80849783 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-17345583/100000000 : ℝ)|^31≤(7531784789/100000000000 : ℝ)^21
          rw [show |(-17345583/100000000 : ℝ)|=(17345583/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 17345583 100000000 7531784789 100000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(94831431/100000000 : ℝ)|^31≤(1849299305023/2000000000000 : ℝ)^21
          rw [show |(94831431/100000000 : ℝ)|=(94831431/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 94831431 100000000 1849299305023 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h133 : (9616603/10000000 : ℝ)*(X 1 0)+(554243/50000000 : ℝ)*(X 1 1)+(-6989941/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(9616603/10000000 : ℝ),(554243/50000000 : ℝ),(-6989941/50000000 : ℝ)] ![(9439234530187/10000000000000 : ℝ),(3247800691/2500000000000 : ℝ),(273886368373/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(9616603/10000000 : ℝ)|^31≤(9439234530187/10000000000000 : ℝ)^21
          rw [show |(9616603/10000000 : ℝ)|=(9616603/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9616603 10000000 9439234530187 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(554243/50000000 : ℝ)|^31≤(3247800691/2500000000000 : ℝ)^21
          rw [show |(554243/50000000 : ℝ)|=(554243/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 554243 50000000 3247800691 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-6989941/50000000 : ℝ)|^31≤(273886368373/5000000000000 : ℝ)^21
          rw [show |(-6989941/50000000 : ℝ)|=(6989941/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6989941 50000000 273886368373 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  by_cases hcut0 : U2 ≤ (1/2 : ℝ)*M2
  · have u0 : (-1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hL0
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(2599210498949/10000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(2599210498949/10000000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u12 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 1 0) ≤ 0 := by
      have hh := hL5
      simp only [M2,U2,V2,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (3717543349/50000000000 : ℝ)*(X 0 0)+(20020955763/250000000000 : ℝ)*(X 0 1)+(10000000000001/10000000000000 : ℝ)*(X 0 2)+(3717543349/50000000000 : ℝ)*(X 1 0)+(20020955763/250000000000 : ℝ)*(X 1 1)+(10000000000001/10000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_1 hpa X orders signs hx 2 hM2
        hL4 hcut0 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (822498599190355581/250000000000000000 : ℝ) := by
      linear_combination (324191/50000000 : ℝ)*u0+(36496507/50000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(27331/25000 : ℝ)*u9+(2723427/20000000 : ℝ)*u12+(27331/25000 : ℝ)*u14+(1 : ℝ)*h34+(26809359/100000000 : ℝ)*h81+(17143823/100000000 : ℝ)*h107+(2408149/100000000 : ℝ)*h114+(207258327/100000000 : ℝ)*h123+(35011643/100000000 : ℝ)*h125+(27416619/25000000 : ℝ)*h127+(972253/20000000 : ℝ)*h128+(2181049/3125000 : ℝ)*h131+(27416619/25000000 : ℝ)*f.sum+(860452797/125000000000000000 : ℝ)*((hB.1 0 0).2)+(406057807/125000000000000000 : ℝ)*((hB.1 0 1).1)+(491217453/125000000000000000 : ℝ)*((hB.1 0 2).1)+(2914364831/250000000000000000 : ℝ)*((hB.1 1 0).2)+(441157001/250000000000000000 : ℝ)*((hB.1 1 1).1)+(121121407/31250000000000000 : ℝ)*((hB.1 1 2).1)+(776569/2500000000000000 : ℝ)*((hB.1 2 0).1)+(978931/250000000000000 : ℝ)*((hB.1 2 1).2)+(33343257/10000000000000000 : ℝ)*((hB.1 2 2).1)
    linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M2 ≤ U2 := (lt_of_not_ge hcut0).le
    have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(2599210498949/10000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(2599210498949/10000000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (3717543349/50000000000 : ℝ)*(X 0 0)+(1639283959007/2500000000000 : ℝ)*(X 0 1)+(7121851197247/10000000000000 : ℝ)*(X 0 2)+(3717543349/50000000000 : ℝ)*(X 1 0)+(1639283959007/2500000000000 : ℝ)*(X 1 1)+(7121851197247/10000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_3 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u15 : (14586281633/80000000000 : ℝ)*(X 0 0)+(2198791383689/5000000000000 : ℝ)*(X 0 1)+(2050406932893/2500000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(2198791383689/5000000000000 : ℝ)*(X 1 1)+(2050406932893/2500000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (70762435175116921023/20000000000000000000 : ℝ) := by
      linear_combination (79086741/100000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(395699/390625 : ℝ)*u9+(17751639/100000000 : ℝ)*u14+(7924643/25000000 : ℝ)*u15+(5462131/20000000 : ℝ)*h0+(25462131/20000000 : ℝ)*h34+(13779037/100000000 : ℝ)*h55+(250783/3125000 : ℝ)*h61+(3048733/20000000 : ℝ)*h81+(7398951/10000000 : ℝ)*h102+(59873789/100000000 : ℝ)*h111+(214233781/100000000 : ℝ)*h114+(808351/6250000 : ℝ)*h116+(47474091/50000000 : ℝ)*h133+(43461563/50000000 : ℝ)*f.sum+(2246965009731/1000000000000000000000 : ℝ)*((hB.1 0 0).2)+(1227275967243/500000000000000000000 : ℝ)*((hB.1 0 1).2)+(21796202983/1000000000000000000000 : ℝ)*((hB.1 0 2).2)+(11335586693/40000000000000000000 : ℝ)*((hB.1 1 0).1)+(1173157610171/500000000000000000000 : ℝ)*((hB.1 1 1).2)+(1071535646983/1000000000000000000000 : ℝ)*((hB.1 1 2).2)+(38810500783/31250000000000000000 : ℝ)*((hB.1 2 0).2)+(179810777067/31250000000000000000 : ℝ)*((hB.1 2 1).2)+(722749361/250000000000000000 : ℝ)*((hB.1 2 2).1)
    linarith only [result,f.failure]

theorem exclude300DoubleSmall262WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h113 : (-7729389/12500000 : ℝ)*(X 0 0)+(7729389/12500000 : ℝ)*(X 0 1)+(6155743/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-7729389/12500000 : ℝ),(7729389/12500000 : ℝ),(6155743/100000000 : ℝ)] ![(4918394036569/10000000000000 : ℝ),(4918394036569/10000000000000 : ℝ),(163210229359/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-7729389/12500000 : ℝ)|^31≤(4918394036569/10000000000000 : ℝ)^21
          rw [show |(-7729389/12500000 : ℝ)|=(7729389/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7729389 12500000 4918394036569 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(7729389/12500000 : ℝ)|^31≤(4918394036569/10000000000000 : ℝ)^21
          rw [show |(7729389/12500000 : ℝ)|=(7729389/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7729389 12500000 4918394036569 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6155743/100000000 : ℝ)|^31≤(163210229359/10000000000000 : ℝ)^21
          rw [show |(6155743/100000000 : ℝ)|=(6155743/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6155743 100000000 163210229359 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (7729389/12500000 : ℝ)*(X 1 0)+(7729389/12500000 : ℝ)*(X 1 1)+(-6155743/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(7729389/12500000 : ℝ),(7729389/12500000 : ℝ),(-6155743/100000000 : ℝ)] ![(4918394036569/10000000000000 : ℝ),(4918394036569/10000000000000 : ℝ),(163210229359/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(7729389/12500000 : ℝ)|^31≤(4918394036569/10000000000000 : ℝ)^21
          rw [show |(7729389/12500000 : ℝ)|=(7729389/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7729389 12500000 4918394036569 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(7729389/12500000 : ℝ)|^31≤(4918394036569/10000000000000 : ℝ)^21
          rw [show |(7729389/12500000 : ℝ)|=(7729389/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7729389 12500000 4918394036569 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-6155743/100000000 : ℝ)|^31≤(163210229359/10000000000000 : ℝ)^21
          rw [show |(-6155743/100000000 : ℝ)|=(6155743/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6155743 100000000 163210229359 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-83991/12500000 : ℝ)*(X 2 0)+(-12500397/20000000 : ℝ)*(X 2 1)+(12500397/20000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-83991/12500000 : ℝ),(-12500397/20000000 : ℝ),(12500397/20000000 : ℝ)] ![(1551152611/2500000000000 : ℝ),(39975175001/80000000000 : ℝ),(39975175001/80000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-83991/12500000 : ℝ)|^31≤(1551152611/2500000000000 : ℝ)^21
          rw [show |(-83991/12500000 : ℝ)|=(83991/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 83991 12500000 1551152611 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-12500397/20000000 : ℝ)|^31≤(39975175001/80000000000 : ℝ)^21
          rw [show |(-12500397/20000000 : ℝ)|=(12500397/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12500397 20000000 39975175001 80000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(12500397/20000000 : ℝ)|^31≤(39975175001/80000000000 : ℝ)^21
          rw [show |(12500397/20000000 : ℝ)|=(12500397/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12500397 20000000 39975175001 80000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (93973/100000000 : ℝ)*(X 0 0)+(49651503/50000000 : ℝ)*(X 0 1)+(4488203/100000000 : ℝ)*(X 0 2)+(93973/100000000 : ℝ)*(X 1 0)+(49651503/50000000 : ℝ)*(X 1 1)+(4488203/100000000 : ℝ)*(X 1 2)+(93973/100000000 : ℝ)*(X 2 0)+(49651503/50000000 : ℝ)*(X 2 1)+(4488203/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(93973/100000000 : ℝ),(49651503/50000000 : ℝ),(4488203/100000000 : ℝ)] ![(340076007/10000000000000 : ℝ),(9897281364127/10000000000000 : ℝ),(12797120597/1250000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(93973/100000000 : ℝ)|^31≤(340076007/10000000000000 : ℝ)^21
          rw [show |(93973/100000000 : ℝ)|=(93973/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 93973 100000000 340076007 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(49651503/50000000 : ℝ)|^31≤(9897281364127/10000000000000 : ℝ)^21
          rw [show |(49651503/50000000 : ℝ)|=(49651503/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49651503 50000000 9897281364127 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4488203/100000000 : ℝ)|^31≤(12797120597/1250000000000 : ℝ)^21
          rw [show |(4488203/100000000 : ℝ)|=(4488203/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4488203 100000000 12797120597 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-87900621/100000000 : ℝ)*(X 0 0)+(29491633/100000000 : ℝ)*(X 0 1)+(789337/20000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-87900621/100000000 : ℝ),(29491633/100000000 : ℝ),(789337/20000000 : ℝ)] ![(2066623905569/2500000000000 : ℝ),(1648824567357/10000000000000 : ℝ),(42339111357/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-87900621/100000000 : ℝ)|^31≤(2066623905569/2500000000000 : ℝ)^21
          rw [show |(-87900621/100000000 : ℝ)|=(87900621/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 87900621 100000000 2066623905569 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29491633/100000000 : ℝ)|^31≤(1648824567357/10000000000000 : ℝ)^21
          rw [show |(29491633/100000000 : ℝ)|=(29491633/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29491633 100000000 1648824567357 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(789337/20000000 : ℝ)|^31≤(42339111357/5000000000000 : ℝ)^21
          rw [show |(789337/20000000 : ℝ)|=(789337/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 789337 20000000 42339111357 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (10980793/12500000 : ℝ)*(X 1 0)+(29247517/100000000 : ℝ)*(X 1 1)+(-4779041/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(10980793/12500000 : ℝ),(29247517/100000000 : ℝ),(-4779041/100000000 : ℝ)] ![(2064740413141/2500000000000 : ℝ),(162871715119/1000000000000 : ℝ),(112319562283/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(10980793/12500000 : ℝ)|^31≤(2064740413141/2500000000000 : ℝ)^21
          rw [show |(10980793/12500000 : ℝ)|=(10980793/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10980793 12500000 2064740413141 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29247517/100000000 : ℝ)|^31≤(162871715119/1000000000000 : ℝ)^21
          rw [show |(29247517/100000000 : ℝ)|=(29247517/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29247517 100000000 162871715119 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4779041/100000000 : ℝ)|^31≤(112319562283/10000000000000 : ℝ)^21
          rw [show |(-4779041/100000000 : ℝ)|=(4779041/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4779041 100000000 112319562283 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (22390659/100000000 : ℝ)*(X 2 0)+(-3540919/12500000 : ℝ)*(X 2 1)+(40581429/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(22390659/100000000 : ℝ),(-3540919/12500000 : ℝ),(40581429/50000000 : ℝ)] ![(548965328717/5000000000000 : ℝ),(1553644613143/10000000000000 : ℝ),(459276446201/625000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(22390659/100000000 : ℝ)|^31≤(548965328717/5000000000000 : ℝ)^21
          rw [show |(22390659/100000000 : ℝ)|=(22390659/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 22390659 100000000 548965328717 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3540919/12500000 : ℝ)|^31≤(1553644613143/10000000000000 : ℝ)^21
          rw [show |(-3540919/12500000 : ℝ)|=(3540919/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3540919 12500000 1553644613143 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(40581429/50000000 : ℝ)|^31≤(459276446201/625000000000 : ℝ)^21
          rw [show |(40581429/50000000 : ℝ)|=(40581429/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 40581429 50000000 459276446201 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h120 : (-170989/20000000 : ℝ)*(X 0 0)+(99751027/100000000 : ℝ)*(X 0 1)+(1859283/100000000 : ℝ)*(X 0 2)+(-170989/20000000 : ℝ)*(X 1 0)+(99751027/100000000 : ℝ)*(X 1 1)+(1859283/100000000 : ℝ)*(X 1 2)+(-170989/20000000 : ℝ)*(X 2 0)+(99751027/100000000 : ℝ)*(X 2 1)+(1859283/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-170989/20000000 : ℝ),(99751027/100000000 : ℝ),(1859283/100000000 : ℝ)] ![(8854149127/10000000000000 : ℝ),(9963268639347/10000000000000 : ℝ),(27875605341/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-170989/20000000 : ℝ)|^31≤(8854149127/10000000000000 : ℝ)^21
          rw [show |(-170989/20000000 : ℝ)|=(170989/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 170989 20000000 8854149127 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(99751027/100000000 : ℝ)|^31≤(9963268639347/10000000000000 : ℝ)^21
          rw [show |(99751027/100000000 : ℝ)|=(99751027/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 99751027 100000000 9963268639347 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1859283/100000000 : ℝ)|^31≤(27875605341/10000000000000 : ℝ)^21
          rw [show |(1859283/100000000 : ℝ)|=(1859283/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1859283 100000000 27875605341 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h121 : (-96322873/100000000 : ℝ)*(X 0 0)+(13347637/100000000 : ℝ)*(X 0 1)+(1793379/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-96322873/100000000 : ℝ),(13347637/100000000 : ℝ),(1793379/100000000 : ℝ)] ![(9461969333183/10000000000000 : ℝ),(255799852739/5000000000000 : ℝ),(26429403181/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-96322873/100000000 : ℝ)|^31≤(9461969333183/10000000000000 : ℝ)^21
          rw [show |(-96322873/100000000 : ℝ)|=(96322873/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 96322873 100000000 9461969333183 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(13347637/100000000 : ℝ)|^31≤(255799852739/5000000000000 : ℝ)^21
          rw [show |(13347637/100000000 : ℝ)|=(13347637/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13347637 100000000 255799852739 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1793379/100000000 : ℝ)|^31≤(26429403181/10000000000000 : ℝ)^21
          rw [show |(1793379/100000000 : ℝ)|=(1793379/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1793379 100000000 26429403181 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h126 : (69236747/100000000 : ℝ)*(X 1 0)+(27414069/50000000 : ℝ)*(X 1 1)+(-3467181/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(69236747/100000000 : ℝ),(27414069/50000000 : ℝ),(-3467181/100000000 : ℝ)] ![(1452936049051/2500000000000 : ℝ),(4118313924301/10000000000000 : ℝ),(69940258809/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(69236747/100000000 : ℝ)|^31≤(1452936049051/2500000000000 : ℝ)^21
          rw [show |(69236747/100000000 : ℝ)|=(69236747/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 69236747 100000000 1452936049051 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(27414069/50000000 : ℝ)|^31≤(4118313924301/10000000000000 : ℝ)^21
          rw [show |(27414069/50000000 : ℝ)|=(27414069/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 27414069 50000000 4118313924301 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3467181/100000000 : ℝ)|^31≤(69940258809/10000000000000 : ℝ)^21
          rw [show |(-3467181/100000000 : ℝ)|=(3467181/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3467181 100000000 69940258809 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h127 : (10019087/100000000 : ℝ)*(X 2 0)+(-5437467/12500000 : ℝ)*(X 2 1)+(3826829/5000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(10019087/100000000 : ℝ),(-5437467/12500000 : ℝ),(3826829/5000000 : ℝ)] ![(334990142587/10000000000000 : ℝ),(2926424966191/10000000000000 : ℝ),(6738583290097/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(10019087/100000000 : ℝ)|^31≤(334990142587/10000000000000 : ℝ)^21
          rw [show |(10019087/100000000 : ℝ)|=(10019087/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10019087 100000000 334990142587 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5437467/12500000 : ℝ)|^31≤(2926424966191/10000000000000 : ℝ)^21
          rw [show |(-5437467/12500000 : ℝ)|=(5437467/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5437467 12500000 2926424966191 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3826829/5000000 : ℝ)|^31≤(6738583290097/10000000000000 : ℝ)^21
          rw [show |(3826829/5000000 : ℝ)|=(3826829/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3826829 5000000 6738583290097 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h130 : (13932617/20000000 : ℝ)*(X 1 0)+(5409707/10000000 : ℝ)*(X 1 1)+(-1088109/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(13932617/20000000 : ℝ),(5409707/10000000 : ℝ),(-1088109/25000000 : ℝ)] ![(1172929964399/2000000000000 : ℝ),(807502019359/2000000000000 : ℝ),(97838486129/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(13932617/20000000 : ℝ)|^31≤(1172929964399/2000000000000 : ℝ)^21
          rw [show |(13932617/20000000 : ℝ)|=(13932617/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13932617 20000000 1172929964399 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(5409707/10000000 : ℝ)|^31≤(807502019359/2000000000000 : ℝ)^21
          rw [show |(5409707/10000000 : ℝ)|=(5409707/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5409707 10000000 807502019359 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1088109/25000000 : ℝ)|^31≤(97838486129/10000000000000 : ℝ)^21
          rw [show |(-1088109/25000000 : ℝ)|=(1088109/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1088109 25000000 97838486129 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h131 : (9459/1562500 : ℝ)*(X 2 0)+(-11772873/25000000 : ℝ)*(X 2 1)+(76275223/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(9459/1562500 : ℝ),(-11772873/25000000 : ℝ),(76275223/100000000 : ℝ)] ![(5319204937/10000000000000 : ℝ),(1645018416863/5000000000000 : ℝ),(6704642446881/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(9459/1562500 : ℝ)|^31≤(5319204937/10000000000000 : ℝ)^21
          rw [show |(9459/1562500 : ℝ)|=(9459/1562500 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9459 1562500 5319204937 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-11772873/25000000 : ℝ)|^31≤(1645018416863/5000000000000 : ℝ)^21
          rw [show |(-11772873/25000000 : ℝ)|=(11772873/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11772873 25000000 1645018416863 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(76275223/100000000 : ℝ)|^31≤(6704642446881/10000000000000 : ℝ)^21
          rw [show |(76275223/100000000 : ℝ)|=(76275223/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 76275223 100000000 6704642446881 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h132 : (-1810999/50000000 : ℝ)*(X 0 0)+(4956271/5000000 : ℝ)*(X 0 1)+(1459239/50000000 : ℝ)*(X 0 2)+(-1810999/50000000 : ℝ)*(X 1 0)+(4956271/5000000 : ℝ)*(X 1 1)+(1459239/50000000 : ℝ)*(X 1 2)+(-1810999/50000000 : ℝ)*(X 2 0)+(4956271/5000000 : ℝ)*(X 2 1)+(1459239/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-1810999/50000000 : ℝ),(4956271/5000000 : ℝ),(1459239/50000000 : ℝ)] ![(14919802077/2000000000000 : ℝ),(2467791146047/2500000000000 : ℝ),(54234860881/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-1810999/50000000 : ℝ)|^31≤(14919802077/2000000000000 : ℝ)^21
          rw [show |(-1810999/50000000 : ℝ)|=(1810999/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1810999 50000000 14919802077 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4956271/5000000 : ℝ)|^31≤(2467791146047/2500000000000 : ℝ)^21
          rw [show |(4956271/5000000 : ℝ)|=(4956271/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4956271 5000000 2467791146047 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1459239/50000000 : ℝ)|^31≤(54234860881/10000000000000 : ℝ)^21
          rw [show |(1459239/50000000 : ℝ)|=(1459239/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1459239 50000000 54234860881 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  by_cases hcut0 : V1 ≤ (1/2 : ℝ)*M1
  · have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u10 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(1312061052971/5000000000000 : ℝ)*(X 0 1)+(-2084234503131/5000000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(1312061052971/5000000000000 : ℝ)*(X 2 1)+(-2084234503131/5000000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_4 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hcut0
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u13 : (1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 2) ≤ 0 := by
      have hh := hL5
      simp only [M2,U2,V2,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u15 : (2599210498949/10000000000000 : ℝ)*(X 0 0)+(-10000000000001/10000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(2599210498949/10000000000000 : ℝ)*(X 1 0)+(-10000000000001/10000000000000 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 2 hM2
        hL4 hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (8676256805526021789/2500000000000000000 : ℝ) := by
      linear_combination (1022031/6250000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(27331/25000 : ℝ)*u10+(5603131/25000000 : ℝ)*u13+(26748947/25000000 : ℝ)*u15+(13078913/50000000 : ℝ)*h34+(749399/6250000 : ℝ)*h60+(582053/25000000 : ℝ)*h88+(86126281/100000000 : ℝ)*h114+(41542221/100000000 : ℝ)*h115+(29761789/50000000 : ℝ)*h120+(70920623/50000000 : ℝ)*h121+(10386881/25000000 : ℝ)*h126+(93823/2500000 : ℝ)*h127+(17015017/25000000 : ℝ)*h131+(115683421/100000000 : ℝ)*f.sum+(1127933487703/250000000000000000000 : ℝ)*((hB.1 0 0).1)+(1236268246947/250000000000000000000 : ℝ)*((hB.1 0 1).2)+(30559131/80000000000000000 : ℝ)*((hB.1 0 2).1)+(229445275703/250000000000000000000 : ℝ)*((hB.1 1 0).1)+(961217117947/250000000000000000000 : ℝ)*((hB.1 1 1).2)+(1086743149/2000000000000000000 : ℝ)*((hB.1 1 2).2)+(315569/1000000000000000 : ℝ)*((hB.1 2 0).2)+(308347673/62500000000000000 : ℝ)*((hB.1 2 1).2)+(42856739/125000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).1)
    linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M1 ≤ V1 := (lt_of_not_ge hcut0).le
    have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u6 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hH2
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (7121851197247/10000000000000 : ℝ)*(X 0 0)+(-1566087749783/5000000000000 : ℝ)*(X 0 1)+(-2084234503131/5000000000000 : ℝ)*(X 0 2)+(7121851197247/10000000000000 : ℝ)*(X 2 0)+(-1566087749783/5000000000000 : ℝ)*(X 2 1)+(-2084234503131/5000000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_5 hpa X orders signs hx 1 hM1
        hL2 hH2 hcut0Lower hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u12 : (1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 2) ≤ 0 := by
      have hh := hL5
      simp only [M2,U2,V2,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (2599210498949/10000000000000 : ℝ)*(X 0 0)+(-10000000000001/10000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(2599210498949/10000000000000 : ℝ)*(X 1 0)+(-10000000000001/10000000000000 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 2 hM2
        hL4 hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (172758742291354653/50000000000000000 : ℝ) := by
      linear_combination (22621253/100000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(3953211/50000000 : ℝ)*u6+(27331/25000 : ℝ)*u9+(12540929/50000000 : ℝ)*u12+(27331/25000 : ℝ)*u14+(4981801/25000000 : ℝ)*h34+(15878559/100000000 : ℝ)*h81+(26094803/100000000 : ℝ)*h113+(902869/5000000 : ℝ)*h116+(109004893/100000000 : ℝ)*h117+(15975729/100000000 : ℝ)*h118+(28793123/25000000 : ℝ)*h119+(99196763/100000000 : ℝ)*h130+(7751927/12500000 : ℝ)*h132+(28793123/25000000 : ℝ)*f.sum+(733434951/250000000000000000 : ℝ)*((hB.1 0 0).1)+(17201319/31250000000000000 : ℝ)*((hB.1 0 1).2)+(1288251703/250000000000000000 : ℝ)*((hB.1 0 2).1)+(67547137/250000000000000000 : ℝ)*((hB.1 1 0).2)+(4677241/2000000000000000 : ℝ)*((hB.1 1 1).1)+(88084431/10000000000000000 : ℝ)*((hB.1 1 2).1)+(114012287/125000000000000000 : ℝ)*((hB.1 2 0).2)+(106706387/50000000000000000 : ℝ)*((hB.1 2 1).1)+(1377091003/250000000000000000 : ℝ)*((hB.1 2 2).1)
    linarith only [result,f.failure]

theorem exclude300DoubleSmall299WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,true,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (14301253/25000000 : ℝ)*(X 1 0)+(12096557/50000000 : ℝ)*(X 1 1)+(14301253/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(14301253/25000000 : ℝ),(12096557/50000000 : ℝ),(14301253/25000000 : ℝ)] ![(4384564877077/10000000000000 : ℝ),(1230868516277/10000000000000 : ℝ),(4384564877077/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(14301253/25000000 : ℝ)|^31≤(4384564877077/10000000000000 : ℝ)^21
          rw [show |(14301253/25000000 : ℝ)|=(14301253/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 14301253 25000000 4384564877077 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(12096557/50000000 : ℝ)|^31≤(1230868516277/10000000000000 : ℝ)^21
          rw [show |(12096557/50000000 : ℝ)|=(12096557/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12096557 50000000 1230868516277 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(14301253/25000000 : ℝ)|^31≤(4384564877077/10000000000000 : ℝ)^21
          rw [show |(14301253/25000000 : ℝ)|=(14301253/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 14301253 25000000 4384564877077 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h122 : (607171/25000000 : ℝ)*(X 2 0)+(8323067/25000000 : ℝ)*(X 2 1)+(-21468563/25000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(607171/25000000 : ℝ),(8323067/25000000 : ℝ),(-21468563/25000000 : ℝ)] ![(41352337617/10000000000000 : ℝ),(985956725893/5000000000000 : ℝ),(998341569919/1250000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(607171/25000000 : ℝ)|^31≤(41352337617/10000000000000 : ℝ)^21
          rw [show |(607171/25000000 : ℝ)|=(607171/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 607171 25000000 41352337617 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(8323067/25000000 : ℝ)|^31≤(985956725893/5000000000000 : ℝ)^21
          rw [show |(8323067/25000000 : ℝ)|=(8323067/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8323067 25000000 985956725893 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-21468563/25000000 : ℝ)|^31≤(998341569919/1250000000000 : ℝ)^21
          rw [show |(-21468563/25000000 : ℝ)|=(21468563/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21468563 25000000 998341569919 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h123 : (-49165521/50000000 : ℝ)*(X 0 0)+(-310173/20000000 : ℝ)*(X 0 1)+(7629631/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-49165521/50000000 : ℝ),(-310173/20000000 : ℝ),(7629631/100000000 : ℝ)] ![(9754611883461/10000000000000 : ℝ),(4265525667/2000000000000 : ℝ),(112029491409/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-49165521/50000000 : ℝ)|^31≤(9754611883461/10000000000000 : ℝ)^21
          rw [show |(-49165521/50000000 : ℝ)|=(49165521/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49165521 50000000 9754611883461 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-310173/20000000 : ℝ)|^31≤(4265525667/2000000000000 : ℝ)^21
          rw [show |(-310173/20000000 : ℝ)|=(310173/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 310173 20000000 4265525667 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(7629631/100000000 : ℝ)|^31≤(112029491409/5000000000000 : ℝ)^21
          rw [show |(7629631/100000000 : ℝ)|=(7629631/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7629631 100000000 112029491409 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h124 : (11237417/20000000 : ℝ)*(X 1 0)+(38545937/100000000 : ℝ)*(X 1 1)+(47013899/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(11237417/20000000 : ℝ),(38545937/100000000 : ℝ),(47013899/100000000 : ℝ)] ![(2134940579509/5000000000000 : ℝ),(1224039879409/5000000000000 : ℝ),(328203751887/1000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(11237417/20000000 : ℝ)|^31≤(2134940579509/5000000000000 : ℝ)^21
          rw [show |(11237417/20000000 : ℝ)|=(11237417/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11237417 20000000 2134940579509 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(38545937/100000000 : ℝ)|^31≤(1224039879409/5000000000000 : ℝ)^21
          rw [show |(38545937/100000000 : ℝ)|=(38545937/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 38545937 100000000 1224039879409 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(47013899/100000000 : ℝ)|^31≤(328203751887/1000000000000 : ℝ)^21
          rw [show |(47013899/100000000 : ℝ)|=(47013899/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 47013899 100000000 328203751887 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h126 : (-96567303/100000000 : ℝ)*(X 0 0)+(-2300741/100000000 : ℝ)*(X 0 1)+(1250023/10000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-96567303/100000000 : ℝ),(-2300741/100000000 : ℝ),(1250023/10000000 : ℝ)] ![(9497435252173/10000000000000 : ℝ),(38177259239/10000000000000 : ℝ),(7256028573/156250000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-96567303/100000000 : ℝ)|^31≤(9497435252173/10000000000000 : ℝ)^21
          rw [show |(-96567303/100000000 : ℝ)|=(96567303/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 96567303 100000000 9497435252173 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-2300741/100000000 : ℝ)|^31≤(38177259239/10000000000000 : ℝ)^21
          rw [show |(-2300741/100000000 : ℝ)|=(2300741/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2300741 100000000 38177259239 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1250023/10000000 : ℝ)|^31≤(7256028573/156250000000 : ℝ)^21
          rw [show |(1250023/10000000 : ℝ)|=(1250023/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1250023 10000000 7256028573 156250000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h128 : (-7790531/100000000 : ℝ)*(X 2 0)+(17172301/100000000 : ℝ)*(X 2 1)+(-11662423/12500000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-7790531/100000000 : ℝ),(17172301/100000000 : ℝ),(-11662423/12500000 : ℝ)] ![(231069088163/10000000000000 : ℝ),(148419547549/2000000000000 : ℝ),(902683151661/1000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-7790531/100000000 : ℝ)|^31≤(231069088163/10000000000000 : ℝ)^21
          rw [show |(-7790531/100000000 : ℝ)|=(7790531/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7790531 100000000 231069088163 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(17172301/100000000 : ℝ)|^31≤(148419547549/2000000000000 : ℝ)^21
          rw [show |(17172301/100000000 : ℝ)|=(17172301/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 17172301 100000000 148419547549 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-11662423/12500000 : ℝ)|^31≤(902683151661/1000000000000 : ℝ)^21
          rw [show |(-11662423/12500000 : ℝ)|=(11662423/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11662423 12500000 902683151661 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h131 : (76233/25000000 : ℝ)*(X 2 0)+(15436889/100000000 : ℝ)*(X 2 1)+(-5977867/6250000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(76233/25000000 : ℝ),(15436889/100000000 : ℝ),(-5977867/6250000 : ℝ)] ![(1932877951/10000000000000 : ℝ),(317051404617/5000000000000 : ℝ),(585247667671/625000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(76233/25000000 : ℝ)|^31≤(1932877951/10000000000000 : ℝ)^21
          rw [show |(76233/25000000 : ℝ)|=(76233/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 76233 25000000 1932877951 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(15436889/100000000 : ℝ)|^31≤(317051404617/5000000000000 : ℝ)^21
          rw [show |(15436889/100000000 : ℝ)|=(15436889/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15436889 100000000 317051404617 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5977867/6250000 : ℝ)|^31≤(585247667671/625000000000 : ℝ)^21
          rw [show |(-5977867/6250000 : ℝ)|=(5977867/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5977867 6250000 585247667671 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  by_cases hcut0 : U2 ≤ (1/2 : ℝ)*M2
  · have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u5 : (1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL2
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(2599210498949/10000000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(2599210498949/10000000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u11 : (1 : ℝ)*(X 0 1)+(-1/2 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 1)+(-1/2 : ℝ)*(X 1 2) ≤ 0 := by
      have hh := hcut0
      simp only [M2,U2,V2,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (-3717543349/50000000000 : ℝ)*(X 0 0)+(-20020955763/250000000000 : ℝ)*(X 0 1)+(-10000000000001/10000000000000 : ℝ)*(X 0 2)+(-3717543349/50000000000 : ℝ)*(X 1 0)+(-20020955763/250000000000 : ℝ)*(X 1 1)+(-10000000000001/10000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_1 hpa X orders signs hx 2 hM2
        hL4 hcut0 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (195922798825403463/62500000000000000 : ℝ) := by
      linear_combination (27331/25000 : ℝ)*u4+(40055491/100000000 : ℝ)*u5+(27331/25000 : ℝ)*u9+(894737/100000000 : ℝ)*u11+(27331/25000 : ℝ)*u14+(1272449/10000000 : ℝ)*h55+(1 : ℝ)*h60+(6069101/20000000 : ℝ)*h81+(472573/100000000 : ℝ)*h107+(102246077/50000000 : ℝ)*h114+(7934639/10000000 : ℝ)*h122+(43259487/100000000 : ℝ)*h123+(30616333/50000000 : ℝ)*h126+(990061/4000000 : ℝ)*h128+(197119/50000000 : ℝ)*h131+(52246077/50000000 : ℝ)*f.sum+(940342231/250000000000000000 : ℝ)*((hB.1 0 0).1)+(41748087/6250000000000000 : ℝ)*((hB.1 0 1).1)+(813940287/250000000000000000 : ℝ)*((hB.1 0 2).2)+(132565069/250000000000000000 : ℝ)*((hB.1 1 0).1)+(3020571661/250000000000000000 : ℝ)*((hB.1 1 1).1)+(538535753/125000000000000000 : ℝ)*((hB.1 1 2).2)+(822801/10000000000000000 : ℝ)*((hB.1 2 0).1)+(600962681/250000000000000000 : ℝ)*((hB.1 2 1).1)+(19740543/31250000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).1)+(1/100000000 : ℝ)*((hB.2.1 2).1)
    linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M2 ≤ U2 := (lt_of_not_ge hcut0).le
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u5 : (1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL2
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(2599210498949/10000000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(2599210498949/10000000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u15 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(-2198791383689/5000000000000 : ℝ)*(X 0 1)+(-2050406932893/2500000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(-2198791383689/5000000000000 : ℝ)*(X 1 1)+(-2050406932893/2500000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (5527023167266279059/1562500000000000000 : ℝ) := by
      linear_combination (27331/25000 : ℝ)*u4+(7895039/100000000 : ℝ)*u5+(27331/25000 : ℝ)*u9+(1418479/2500000 : ℝ)*u15+(28822079/100000000 : ℝ)*h0+(93648351/100000000 : ℝ)*h43+(14461047/100000000 : ℝ)*h55+(128822079/100000000 : ℝ)*h60+(62809539/100000000 : ℝ)*h81+(93648351/100000000 : ℝ)*h103+(2128617/50000000 : ℝ)*h107+(1314621/2500000 : ℝ)*h111+(22247043/10000000 : ℝ)*h124+(93648351/100000000 : ℝ)*f.sum+(103478261/62500000000000000 : ℝ)*((hB.1 0 0).2)+(6627720439/3125000000000000000 : ℝ)*((hB.1 0 1).2)+(726562057/1562500000000000000 : ℝ)*((hB.1 0 2).1)+(273986511/62500000000000000 : ℝ)*((hB.1 1 0).1)+(888998841/781250000000000000 : ℝ)*((hB.1 1 1).2)+(2244370891/781250000000000000 : ℝ)*((hB.1 1 2).1)+(30357747/125000000000000000 : ℝ)*((hB.1 2 1).2)+(95895657/31250000000000000 : ℝ)*((hB.1 2 2).2)
    linarith only [result,f.failure]

theorem exclude300DoubleSmall314WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h38 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(N 2)+(-1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    linarith only [f.reverse 0 1 2 (by decide) (by decide) (by decide)]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h115 : (-80902187/100000000 : ℝ)*(X 0 0)+(-35990471/100000000 : ℝ)*(X 0 1)+(-3169041/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-80902187/100000000 : ℝ),(-35990471/100000000 : ℝ),(-3169041/25000000 : ℝ)] ![(1462722058677/2000000000000 : ℝ),(2212321596413/10000000000000 : ℝ),(237033216831/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-80902187/100000000 : ℝ)|^31≤(1462722058677/2000000000000 : ℝ)^21
          rw [show |(-80902187/100000000 : ℝ)|=(80902187/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 80902187 100000000 1462722058677 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-35990471/100000000 : ℝ)|^31≤(2212321596413/10000000000000 : ℝ)^21
          rw [show |(-35990471/100000000 : ℝ)|=(35990471/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 35990471 100000000 2212321596413 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3169041/25000000 : ℝ)|^31≤(237033216831/5000000000000 : ℝ)^21
          rw [show |(-3169041/25000000 : ℝ)|=(3169041/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3169041 25000000 237033216831 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (1429189/10000000 : ℝ)*(X 2 0)+(16256101/20000000 : ℝ)*(X 2 1)+(-2150281/6250000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(1429189/10000000 : ℝ),(16256101/20000000 : ℝ),(-2150281/6250000 : ℝ)] ![(282957633391/5000000000000 : ℝ),(7364152457559/10000000000000 : ℝ),(258741317153/1250000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(1429189/10000000 : ℝ)|^31≤(282957633391/5000000000000 : ℝ)^21
          rw [show |(1429189/10000000 : ℝ)|=(1429189/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1429189 10000000 282957633391 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(16256101/20000000 : ℝ)|^31≤(7364152457559/10000000000000 : ℝ)^21
          rw [show |(16256101/20000000 : ℝ)|=(16256101/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 16256101 20000000 7364152457559 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-2150281/6250000 : ℝ)|^31≤(258741317153/1250000000000 : ℝ)^21
          rw [show |(-2150281/6250000 : ℝ)|=(2150281/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2150281 6250000 258741317153 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (-8339977/12500000 : ℝ)*(X 0 0)+(-21066667/50000000 : ℝ)*(X 0 1)+(-15088297/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-8339977/12500000 : ℝ),(-21066667/50000000 : ℝ),(-15088297/50000000 : ℝ)] ![(5502583840999/10000000000000 : ℝ),(2791748037257/10000000000000 : ℝ),(852833277981/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-8339977/12500000 : ℝ)|^31≤(5502583840999/10000000000000 : ℝ)^21
          rw [show |(-8339977/12500000 : ℝ)|=(8339977/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8339977 12500000 5502583840999 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-21066667/50000000 : ℝ)|^31≤(2791748037257/10000000000000 : ℝ)^21
          rw [show |(-21066667/50000000 : ℝ)|=(21066667/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21066667 50000000 2791748037257 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-15088297/50000000 : ℝ)|^31≤(852833277981/5000000000000 : ℝ)^21
          rw [show |(-15088297/50000000 : ℝ)|=(15088297/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15088297 50000000 852833277981 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (84705051/100000000 : ℝ)*(X 1 0)+(-34731087/100000000 : ℝ)*(X 1 1)+(3611019/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(84705051/100000000 : ℝ),(-34731087/100000000 : ℝ),(3611019/100000000 : ℝ)] ![(1956682749179/2500000000000 : ℝ),(2099001943091/10000000000000 : ℝ),(7426544857/1000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(84705051/100000000 : ℝ)|^31≤(1956682749179/2500000000000 : ℝ)^21
          rw [show |(84705051/100000000 : ℝ)|=(84705051/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 84705051 100000000 1956682749179 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-34731087/100000000 : ℝ)|^31≤(2099001943091/10000000000000 : ℝ)^21
          rw [show |(-34731087/100000000 : ℝ)|=(34731087/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 34731087 100000000 2099001943091 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3611019/100000000 : ℝ)|^31≤(7426544857/1000000000000 : ℝ)^21
          rw [show |(3611019/100000000 : ℝ)|=(3611019/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3611019 100000000 7426544857 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h120 : (20445881/100000000 : ℝ)*(X 2 0)+(22804189/25000000 : ℝ)*(X 2 1)+(-9483881/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(20445881/100000000 : ℝ),(22804189/25000000 : ℝ),(-9483881/100000000 : ℝ)] ![(480057096871/5000000000000 : ℝ),(4365485430969/5000000000000 : ℝ),(308913307823/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(20445881/100000000 : ℝ)|^31≤(480057096871/5000000000000 : ℝ)^21
          rw [show |(20445881/100000000 : ℝ)|=(20445881/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 20445881 100000000 480057096871 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(22804189/25000000 : ℝ)|^31≤(4365485430969/5000000000000 : ℝ)^21
          rw [show |(22804189/25000000 : ℝ)|=(22804189/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 22804189 25000000 4365485430969 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-9483881/100000000 : ℝ)|^31≤(308913307823/10000000000000 : ℝ)^21
          rw [show |(-9483881/100000000 : ℝ)|=(9483881/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9483881 100000000 308913307823 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h121 : (-11073591/20000000 : ℝ)*(X 0 0)+(-806839/1562500 : ℝ)*(X 0 1)+(-4275549/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-11073591/20000000 : ℝ),(-806839/1562500 : ℝ),(-4275549/12500000 : ℝ)] ![(4178309613623/10000000000000 : ℝ),(471188215483/1250000000000 : ℝ),(1026091536813/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-11073591/20000000 : ℝ)|^31≤(4178309613623/10000000000000 : ℝ)^21
          rw [show |(-11073591/20000000 : ℝ)|=(11073591/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11073591 20000000 4178309613623 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-806839/1562500 : ℝ)|^31≤(471188215483/1250000000000 : ℝ)^21
          rw [show |(-806839/1562500 : ℝ)|=(806839/1562500 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 806839 1562500 471188215483 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4275549/12500000 : ℝ)|^31≤(1026091536813/5000000000000 : ℝ)^21
          rw [show |(-4275549/12500000 : ℝ)|=(4275549/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4275549 12500000 1026091536813 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h125 : (18401007/25000000 : ℝ)*(X 1 0)+(-22672531/50000000 : ℝ)*(X 1 1)+(2725577/20000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(18401007/25000000 : ℝ),(-22672531/50000000 : ℝ),(2725577/20000000 : ℝ)] ![(3180470612779/5000000000000 : ℝ),(3111521865281/10000000000000 : ℝ),(263767656423/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(18401007/25000000 : ℝ)|^31≤(3180470612779/5000000000000 : ℝ)^21
          rw [show |(18401007/25000000 : ℝ)|=(18401007/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 18401007 25000000 3180470612779 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-22672531/50000000 : ℝ)|^31≤(3111521865281/10000000000000 : ℝ)^21
          rw [show |(-22672531/50000000 : ℝ)|=(22672531/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 22672531 50000000 3111521865281 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2725577/20000000 : ℝ)|^31≤(263767656423/5000000000000 : ℝ)^21
          rw [show |(2725577/20000000 : ℝ)|=(2725577/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2725577 20000000 263767656423 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h131 : (43929889/50000000 : ℝ)*(X 1 0)+(-3234243/12500000 : ℝ)*(X 1 1)+(5456203/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(43929889/50000000 : ℝ),(-3234243/12500000 : ℝ),(5456203/50000000 : ℝ)] ![(2065206541281/2500000000000 : ℝ),(33979221191/250000000000 : ℝ),(95000838087/2500000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(43929889/50000000 : ℝ)|^31≤(2065206541281/2500000000000 : ℝ)^21
          rw [show |(43929889/50000000 : ℝ)|=(43929889/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 43929889 50000000 2065206541281 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3234243/12500000 : ℝ)|^31≤(33979221191/250000000000 : ℝ)^21
          rw [show |(-3234243/12500000 : ℝ)|=(3234243/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3234243 12500000 33979221191 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(5456203/50000000 : ℝ)|^31≤(95000838087/2500000000000 : ℝ)^21
          rw [show |(5456203/50000000 : ℝ)|=(5456203/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5456203 50000000 95000838087 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  by_cases hcut0 : U1 ≤ (1/2 : ℝ)*M1
  · have u0 : (-1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hL0
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u6 : (1/2 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(1/2 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hcut0
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(3717543349/50000000000 : ℝ)*(X 0 1)+(20020955763/250000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(3717543349/50000000000 : ℝ)*(X 2 1)+(20020955763/250000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_1 hpa X orders signs hx 1 hM1
        hL2 hcut0 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u11 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ 0 := by
      have hh := hH4
      simp only [M2,U2,V2,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (2599210498949/10000000000000 : ℝ)*(X 0 0)+(10000000000001/10000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(2599210498949/10000000000000 : ℝ)*(X 1 0)+(10000000000001/10000000000000 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 2 hM2
        hL4 hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (773331635843268669669/250000000000000000000 : ℝ) := by
      linear_combination (8865067/25000000 : ℝ)*u0+(6909557/100000000 : ℝ)*u2+(58914449/50000000 : ℝ)*u4+(4252449/25000000 : ℝ)*u6+(27331/25000 : ℝ)*u9+(221689/100000000 : ℝ)*u11+(27331/25000 : ℝ)*u14+(1 : ℝ)*h34+(4252449/50000000 : ℝ)*h38+(18323919/50000000 : ℝ)*h81+(94605983/100000000 : ℝ)*h98+(74089247/100000000 : ℝ)*h115+(25804327/20000000 : ℝ)*h118+(67392607/100000000 : ℝ)*h119+(11055793/25000000 : ℝ)*h125+(103110881/100000000 : ℝ)*f.sum+(76830251/10000000000000000 : ℝ)*((hB.1 0 0).2)+(56478693/31250000000000000 : ℝ)*((hB.1 0 1).2)+(192641991/50000000000000000 : ℝ)*((hB.1 0 2).2)+(551770026449/500000000000000000000 : ℝ)*((hB.1 1 0).2)+(1966935597899/500000000000000000000 : ℝ)*((hB.1 1 1).1)+(15931131983/4000000000000000000 : ℝ)*((hB.1 1 2).1)+(4252449/500000000000000000000 : ℝ)*((hB.1 2 0).2)+(1528012185899/500000000000000000000 : ℝ)*((hB.1 2 1).1)+(9486458703/4000000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).2)
    linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M1 ≤ U1 := (lt_of_not_ge hcut0).le
    have u0 : (-1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hL0
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u8 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hH3
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (7121851197247/10000000000000 : ℝ)*(X 0 0)+(3717543349/50000000000 : ℝ)*(X 0 1)+(1639283959007/2500000000000 : ℝ)*(X 0 2)+(7121851197247/10000000000000 : ℝ)*(X 2 0)+(3717543349/50000000000 : ℝ)*(X 2 1)+(1639283959007/2500000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_3 hpa X orders signs hx 1 hM1
        hcut0Lower hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u15 : (2599210498949/10000000000000 : ℝ)*(X 0 0)+(10000000000001/10000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(2599210498949/10000000000000 : ℝ)*(X 1 0)+(10000000000001/10000000000000 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 2 hM2
        hL4 hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1777584389034969294267/500000000000000000000 : ℝ) := by
      linear_combination (2197403/4000000 : ℝ)*u0+(1004457/10000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(724629/12500000 : ℝ)*u8+(14068723/20000000 : ℝ)*u9+(54081229/50000000 : ℝ)*u15+(6049099/20000000 : ℝ)*h0+(129083953/100000000 : ℝ)*h34+(7796077/20000000 : ℝ)*h85+(580771/50000000 : ℝ)*h88+(14097103/20000000 : ℝ)*h117+(21398907/100000000 : ℝ)*h120+(222129917/100000000 : ℝ)*h121+(1892839/50000000 : ℝ)*h125+(44630143/50000000 : ℝ)*h131+(23261491/25000000 : ℝ)*f.sum+(271188784547/1000000000000000000000 : ℝ)*((hB.1 0 0).1)+(5815845622417/1000000000000000000000 : ℝ)*((hB.1 0 1).2)+(79449240189/50000000000000000000 : ℝ)*((hB.1 0 2).2)+(1297185066321/500000000000000000000 : ℝ)*((hB.1 1 0).1)+(1543997156771/500000000000000000000 : ℝ)*((hB.1 1 1).2)+(16605379357/4000000000000000000 : ℝ)*((hB.1 1 2).1)+(401772880781/200000000000000000000 : ℝ)*((hB.1 2 0).1)+(12313165113/8000000000000000000 : ℝ)*((hB.1 2 1).1)+(240225765697/100000000000000000000 : ℝ)*((hB.1 2 2).1)
    linarith only [result,f.failure]

theorem exclude300DoubleSmall315WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,true,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h94 : (1 : ℝ)*(X 2 0)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h115 : (66656827/100000000 : ℝ)*(X 1 0)+(2322927/4000000 : ℝ)*(X 1 1)+(1580623/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(66656827/100000000 : ℝ),(2322927/4000000 : ℝ),(1580623/100000000 : ℝ)] ![(5494916914623/10000000000000 : ℝ),(280196691239/625000000000 : ℝ),(4386897447/2000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(66656827/100000000 : ℝ)|^31≤(5494916914623/10000000000000 : ℝ)^21
          rw [show |(66656827/100000000 : ℝ)|=(66656827/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 66656827 100000000 5494916914623 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2322927/4000000 : ℝ)|^31≤(280196691239/625000000000 : ℝ)^21
          rw [show |(2322927/4000000 : ℝ)|=(2322927/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2322927 4000000 280196691239 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1580623/100000000 : ℝ)|^31≤(4386897447/2000000000000 : ℝ)^21
          rw [show |(1580623/100000000 : ℝ)|=(1580623/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1580623 100000000 4386897447 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (-705643/6250000 : ℝ)*(X 2 0)+(-12164919/20000000 : ℝ)*(X 2 1)+(-12164919/20000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-705643/6250000 : ℝ),(-12164919/20000000 : ℝ),(-12164919/20000000 : ℝ)] ![(49948469567/1250000000000 : ℝ),(4800205272341/10000000000000 : ℝ),(4800205272341/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-705643/6250000 : ℝ)|^31≤(49948469567/1250000000000 : ℝ)^21
          rw [show |(-705643/6250000 : ℝ)|=(705643/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 705643 6250000 49948469567 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-12164919/20000000 : ℝ)|^31≤(4800205272341/10000000000000 : ℝ)^21
          rw [show |(-12164919/20000000 : ℝ)|=(12164919/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12164919 20000000 4800205272341 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-12164919/20000000 : ℝ)|^31≤(4800205272341/10000000000000 : ℝ)^21
          rw [show |(-12164919/20000000 : ℝ)|=(12164919/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12164919 20000000 4800205272341 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h120 : (-49819597/50000000 : ℝ)*(X 0 0)+(2826099/100000000 : ℝ)*(X 0 1)+(-25619/10000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-49819597/50000000 : ℝ),(2826099/100000000 : ℝ),(-25619/10000000 : ℝ)] ![(4973391972993/5000000000000 : ℝ),(2068795389/400000000000 : ℝ),(74733301/500000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-49819597/50000000 : ℝ)|^31≤(4973391972993/5000000000000 : ℝ)^21
          rw [show |(-49819597/50000000 : ℝ)|=(49819597/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49819597 50000000 4973391972993 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2826099/100000000 : ℝ)|^31≤(2068795389/400000000000 : ℝ)^21
          rw [show |(2826099/100000000 : ℝ)|=(2826099/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2826099 100000000 2068795389 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-25619/10000000 : ℝ)|^31≤(74733301/500000000000 : ℝ)^21
          rw [show |(-25619/10000000 : ℝ)|=(25619/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 25619 10000000 74733301 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h121 : (27596871/50000000 : ℝ)*(X 1 0)+(51293757/100000000 : ℝ)*(X 1 1)+(1088699/3125000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(27596871/50000000 : ℝ),(51293757/100000000 : ℝ),(1088699/3125000 : ℝ)] ![(831783372377/2000000000000 : ℝ),(3732501500643/10000000000000 : ℝ),(421716006077/2000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(27596871/50000000 : ℝ)|^31≤(831783372377/2000000000000 : ℝ)^21
          rw [show |(27596871/50000000 : ℝ)|=(27596871/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 27596871 50000000 831783372377 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(51293757/100000000 : ℝ)|^31≤(3732501500643/10000000000000 : ℝ)^21
          rw [show |(51293757/100000000 : ℝ)|=(51293757/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51293757 100000000 3732501500643 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1088699/3125000 : ℝ)|^31≤(421716006077/2000000000000 : ℝ)^21
          rw [show |(1088699/3125000 : ℝ)|=(1088699/3125000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1088699 3125000 421716006077 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h124 : (55751217/100000000 : ℝ)*(X 1 0)+(3343787/6250000 : ℝ)*(X 1 1)+(6275843/20000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(55751217/100000000 : ℝ),(3343787/6250000 : ℝ),(6275843/20000000 : ℝ)] ![(4221075217903/10000000000000 : ℝ),(496495763561/1250000000000 : ℝ),(1806957028867/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(55751217/100000000 : ℝ)|^31≤(4221075217903/10000000000000 : ℝ)^21
          rw [show |(55751217/100000000 : ℝ)|=(55751217/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 55751217 100000000 4221075217903 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3343787/6250000 : ℝ)|^31≤(496495763561/1250000000000 : ℝ)^21
          rw [show |(3343787/6250000 : ℝ)|=(3343787/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3343787 6250000 496495763561 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6275843/20000000 : ℝ)|^31≤(1806957028867/10000000000000 : ℝ)^21
          rw [show |(6275843/20000000 : ℝ)|=(6275843/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6275843 20000000 1806957028867 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h128 : (-12429187/100000000 : ℝ)*(X 2 0)+(-2708523/3125000 : ℝ)*(X 2 1)+(-26943301/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-12429187/100000000 : ℝ),(-2708523/3125000 : ℝ),(-26943301/100000000 : ℝ)] ![(460495054841/10000000000000 : ℝ),(8096601175147/10000000000000 : ℝ),(1442902213091/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-12429187/100000000 : ℝ)|^31≤(460495054841/10000000000000 : ℝ)^21
          rw [show |(-12429187/100000000 : ℝ)|=(12429187/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12429187 100000000 460495054841 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-2708523/3125000 : ℝ)|^31≤(8096601175147/10000000000000 : ℝ)^21
          rw [show |(-2708523/3125000 : ℝ)|=(2708523/3125000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2708523 3125000 8096601175147 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26943301/100000000 : ℝ)|^31≤(1442902213091/10000000000000 : ℝ)^21
          rw [show |(-26943301/100000000 : ℝ)|=(26943301/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26943301 100000000 1442902213091 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h129 : (-99682637/100000000 : ℝ)*(X 0 0)+(208011/10000000 : ℝ)*(X 0 1)+(2903/250000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-99682637/100000000 : ℝ),(208011/10000000 : ℝ),(2903/250000 : ℝ)] ![(9953186596029/10000000000000 : ℝ),(32898418203/10000000000000 : ℝ),(6956714609/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-99682637/100000000 : ℝ)|^31≤(9953186596029/10000000000000 : ℝ)^21
          rw [show |(-99682637/100000000 : ℝ)|=(99682637/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 99682637 100000000 9953186596029 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(208011/10000000 : ℝ)|^31≤(32898418203/10000000000000 : ℝ)^21
          rw [show |(208011/10000000 : ℝ)|=(208011/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 208011 10000000 32898418203 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2903/250000 : ℝ)|^31≤(6956714609/5000000000000 : ℝ)^21
          rw [show |(2903/250000 : ℝ)|=(2903/250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2903 250000 6956714609 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  by_cases hcut0 : U2 ≤ (1/2 : ℝ)*M2
  · have u1 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hH0
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u6 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hH2
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u7 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hL3
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(2599210498949/10000000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(2599210498949/10000000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u12 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 1 0) ≤ 0 := by
      have hh := hL5
      simp only [M2,U2,V2,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (-3717543349/50000000000 : ℝ)*(X 0 0)+(-10000000000001/10000000000000 : ℝ)*(X 0 1)+(-20020955763/250000000000 : ℝ)*(X 0 2)+(-3717543349/50000000000 : ℝ)*(X 1 0)+(-10000000000001/10000000000000 : ℝ)*(X 1 1)+(-20020955763/250000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_1 hpa X orders signs hx 2 hM2
        hL4 hcut0 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (171893856997523841/50000000000000000 : ℝ) := by
      linear_combination (9624237/50000000 : ℝ)*u1+(27331/25000 : ℝ)*u4+(2352553/50000000 : ℝ)*u6+(86152523/100000000 : ℝ)*u7+(27331/25000 : ℝ)*u9+(6380177/100000000 : ℝ)*u12+(27331/25000 : ℝ)*u14+(1 : ℝ)*h60+(15244571/100000000 : ℝ)*h94+(23285163/25000000 : ℝ)*h99+(2932367/20000000 : ℝ)*h107+(80502819/100000000 : ℝ)*h115+(6210677/100000000 : ℝ)*h119+(1145959/1000000 : ℝ)*h120+(134093081/100000000 : ℝ)*h124+(1145959/1000000 : ℝ)*f.sum+(3246891469/250000000000000000 : ℝ)*((hB.1 0 0).2)+(78279307/31250000000000000 : ℝ)*((hB.1 0 1).2)+(1877907999/250000000000000000 : ℝ)*((hB.1 0 2).1)+(2051208881/250000000000000000 : ℝ)*((hB.1 1 0).2)+(26512179/10000000000000000 : ℝ)*((hB.1 1 1).1)+(111481761/50000000000000000 : ℝ)*((hB.1 1 2).1)+(2000311/625000000000000 : ℝ)*((hB.1 2 0).2)+(437144881/250000000000000000 : ℝ)*((hB.1 2 1).1)+(1402814369/250000000000000000 : ℝ)*((hB.1 2 2).1)
    linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M2 ≤ U2 := (lt_of_not_ge hcut0).le
    have u1 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hH0
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u5 : (1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL2
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u7 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hL3
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(2599210498949/10000000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(2599210498949/10000000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_0 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (-3717543349/50000000000 : ℝ)*(X 0 0)+(-7121851197247/10000000000000 : ℝ)*(X 0 1)+(-1639283959007/2500000000000 : ℝ)*(X 0 2)+(-3717543349/50000000000 : ℝ)*(X 1 0)+(-7121851197247/10000000000000 : ℝ)*(X 1 1)+(-1639283959007/2500000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_3 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u15 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(-2050406932893/2500000000000 : ℝ)*(X 0 1)+(-2198791383689/5000000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(-2050406932893/2500000000000 : ℝ)*(X 1 1)+(-2198791383689/5000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1774412361660906865509/500000000000000000000 : ℝ) := by
      linear_combination (512001/25000000 : ℝ)*u1+(97783317/100000000 : ℝ)*u4+(6376049/25000000 : ℝ)*u5+(15497151/25000000 : ℝ)*u7+(27331/25000 : ℝ)*u9+(7330953/20000000 : ℝ)*u14+(17610203/25000000 : ℝ)*u15+(1799811/6250000 : ℝ)*h0+(11540683/100000000 : ℝ)*h35+(63284277/50000000 : ℝ)*h60+(2228423/100000000 : ℝ)*h88+(10669433/25000000 : ℝ)*h119+(2613521/1250000 : ℝ)*h121+(37606971/100000000 : ℝ)*h128+(94053809/100000000 : ℝ)*h129+(41256563/50000000 : ℝ)*f.sum+(1618217471/400000000000000000 : ℝ)*((hB.1 0 0).1)+(614046648419/1000000000000000000000 : ℝ)*((hB.1 0 1).2)+(693545542911/250000000000000000000 : ℝ)*((hB.1 0 2).1)+(5568574129817/1000000000000000000000 : ℝ)*((hB.1 1 0).2)+(1351252654437/250000000000000000000 : ℝ)*((hB.1 1 1).1)+(1779461113019/1000000000000000000000 : ℝ)*((hB.1 1 2).1)+(6052927759317/1000000000000000000000 : ℝ)*((hB.1 2 0).2)+(4121183666167/1000000000000000000000 : ℝ)*((hB.1 2 1).1)+(24910038347/8000000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*(hB.2.2.2.2)
    linarith only [result,f.failure]

end HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup194_262_299_314_315_322Cell0
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

private theorem bridgeWideChart {p : ℝ} (ha : 3 ≤ p) {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) X orders signs) :
    OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) X orders signs := by
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) ha
  have k : (27331/25000:ℝ) ≤ lower300K p := by
    unfold lower300K
    linarith only [inv]
  have cap : 3*lower300Q p ≤ (2525301/1000000:ℝ) := by
    unfold lower300Q
    linarith only [inv]
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k (by linarith only [ha]) chart.raw k) cap,
    chart.permutation,chart.main,chart.ordered⟩

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 6) :
    Lower300Adverse p ((![194,262,299,314,315,322] : Fin 6 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (194 : Fin 409)).1 (representativePattern (194 : Fin 409)).2 at fixed
    have pattern : representativePattern (194 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup194_262_299_314_315_322Cell0.exclude300DoubleSmall194WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (262 : Fin 409)).1 (representativePattern (262 : Fin 409)).2 at fixed
    have pattern : representativePattern (262 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup194_262_299_314_315_322Cell0.exclude300DoubleSmall262WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (299 : Fin 409)).1 (representativePattern (299 : Fin 409)).2 at fixed
    have pattern : representativePattern (299 : Fin 409) = (![![0,1,2],![0,2,1],![2,1,0]], ![![true,true,true],![false,true,false],![true,true,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup194_262_299_314_315_322Cell0.exclude300DoubleSmall299WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (314 : Fin 409)).1 (representativePattern (314 : Fin 409)).2 at fixed
    have pattern : representativePattern (314 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup194_262_299_314_315_322Cell0.exclude300DoubleSmall314WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (315 : Fin 409)).1 (representativePattern (315 : Fin 409)).2 at fixed
    have pattern : representativePattern (315 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,false,false],![true,true,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup194_262_299_314_315_322Cell0.exclude300DoubleSmall315WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (322 : Fin 409)).1 (representativePattern (322 : Fin 409)).2 at fixed
    have pattern : representativePattern (322 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup194_262_299_314_315_322Cell0.exclude300DoubleSmall322WideDirectCell0 p ha hb _ fixed

#print axioms solution
