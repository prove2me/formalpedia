-- Prove2me | solution 1 for Hlawka290.bridge_double_small_100_144_160_186
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:41:58.939168+00:00
-- url     : https://prove2.me/submissions/2a277a9e-f3aa-4354-b7a6-dd00be30a3e7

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

namespace HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup100_144_160_186Cell0

private theorem signed_main_le_norm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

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

private theorem chart_vertex_2 : lpNorm (3 : ℝ) ![1,(1/2 : ℝ),(1/2 : ℝ)] ≤ (4622721081527/4000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1/2 : ℝ)) (X:=(1250000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 2 1250000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hc : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := by
    simpa using (rpow_le_of_pow_le (x:=(1/2 : ℝ)) (X:=(1250000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 1 2 1250000000001 10000000000000 3 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hr : (6250000000001/5000000000000 : ℝ) ≤ (4622721081527/4000000000000 : ℝ)^(3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x:=(4622721081527/4000000000000 : ℝ)) (X:=(6250000000001/5000000000000 : ℝ)) (by norm_num)
      3 1 (by norm_num) (by convert rational_nat_power_le 6250000000001 5000000000000 4622721081527 4000000000000 1 3 (by decide) (by decide) rfl using 1 <;> norm_num))
  apply norm_cap_power_sum (p := (3 : ℝ)) (a := (3 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢ <;>
      linarith only [hb,hc,hr]

private theorem chart_vertex_3 : lpNorm (3 : ℝ) ![1,(1 : ℝ),(1/2 : ℝ)] ≤ (3214101988323/2500000000000 : ℝ) := by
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

private theorem chart_rectangle_0 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000000001/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(2599210498949/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+(128598727171/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  refine HlawkaSchatten.MiddlePrimal.chart_clipped_rectangle_cap
    (l:=(0 : ℝ)) (u:=(1 : ℝ)) (l':=(0 : ℝ)) (u':=(1/2 : ℝ))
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
      exact chart_vertex_3

private theorem chart_vertex_4 : lpNorm (3 : ℝ) ![1,(1/2 : ℝ),(0 : ℝ)] ≤ (10400419115261/10000000000000 : ℝ) := by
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

private theorem chart_vertex_5 : lpNorm (3 : ℝ) ![1,(1/2 : ℝ),(1/2 : ℝ)] ≤ (10772173450161/10000000000000 : ℝ) := by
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
      exact chart_vertex_4
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_0
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_5
  · intro possible
    norm_num at possible

private theorem chart_vertex_6 : lpNorm (3 : ℝ) ![1,(1 : ℝ),(1 : ℝ)] ≤ (576899828123/400000000000 : ℝ) := by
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

private theorem chart_rectangle_2 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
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
      exact chart_vertex_6
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6

private theorem chart_vertex_7 : lpNorm (3 : ℝ) ![1,(1 : ℝ),(0 : ℝ)] ≤ (547159481331/400000000000 : ℝ) := by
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
      exact chart_vertex_4
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_7
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_5
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6

private theorem chart_rectangle_4 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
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
      exact chart_vertex_5
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_3
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_5
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6

private theorem chart_vertex_8 : lpNorm (3 : ℝ) ![1,(1/2 : ℝ),(1/2 : ℝ)] ≤ (22624123434647/20000000000000 : ℝ) := by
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

private theorem chart_rectangle_5 {p k A d : ℝ} (hpa : (3 : ℝ) ≤ p)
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
      exact chart_vertex_4
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_1
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_8
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6
  · intro possible
    constructor
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6
    · norm_num [HlawkaSchatten.MiddlePrimal.BelowPairCap]
      exact chart_vertex_6

theorem exclude300DoubleSmall144WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h81 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h95 : (-1 : ℝ)*(X 2 0)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h112 : (16067/12500000 : ℝ)*(X 0 0)+(15259981/20000000 : ℝ)*(X 0 1)+(-47106773/100000000 : ℝ)*(X 0 2)+(16067/12500000 : ℝ)*(X 1 0)+(15259981/20000000 : ℝ)*(X 1 1)+(-47106773/100000000 : ℝ)*(X 1 2)+(16067/12500000 : ℝ)*(X 2 0)+(15259981/20000000 : ℝ)*(X 2 1)+(-47106773/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(16067/12500000 : ℝ),(15259981/20000000 : ℝ),(-47106773/100000000 : ℝ)] ![(33748147/625000000000 : ℝ),(6707845383469/10000000000000 : ℝ),(3291612941951/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(16067/12500000 : ℝ)|^31≤(33748147/625000000000 : ℝ)^21
          rw [show |(16067/12500000 : ℝ)|=(16067/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 16067 12500000 33748147 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(15259981/20000000 : ℝ)|^31≤(6707845383469/10000000000000 : ℝ)^21
          rw [show |(15259981/20000000 : ℝ)|=(15259981/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15259981 20000000 6707845383469 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-47106773/100000000 : ℝ)|^31≤(3291612941951/10000000000000 : ℝ)^21
          rw [show |(-47106773/100000000 : ℝ)|=(47106773/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 47106773 100000000 3291612941951 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (-60567097/100000000 : ℝ)*(X 0 0)+(496457/4000000 : ℝ)*(X 0 1)+(-60567097/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-60567097/100000000 : ℝ),(496457/4000000 : ℝ),(-60567097/100000000 : ℝ)] ![(4770237218221/10000000000000 : ℝ),(459523944269/10000000000000 : ℝ),(4770237218221/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-60567097/100000000 : ℝ)|^31≤(4770237218221/10000000000000 : ℝ)^21
          rw [show |(-60567097/100000000 : ℝ)|=(60567097/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 60567097 100000000 4770237218221 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(496457/4000000 : ℝ)|^31≤(459523944269/10000000000000 : ℝ)^21
          rw [show |(496457/4000000 : ℝ)|=(496457/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 496457 4000000 459523944269 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-60567097/100000000 : ℝ)|^31≤(4770237218221/10000000000000 : ℝ)^21
          rw [show |(-60567097/100000000 : ℝ)|=(60567097/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 60567097 100000000 4770237218221 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (45471283/50000000 : ℝ)*(X 1 0)+(23324257/100000000 : ℝ)*(X 1 1)+(-2795081/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(45471283/50000000 : ℝ),(23324257/100000000 : ℝ),(-2795081/50000000 : ℝ)] ![(1086532076723/1250000000000 : ℝ),(1166175523557/10000000000000 : ℝ),(141566279741/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(45471283/50000000 : ℝ)|^31≤(1086532076723/1250000000000 : ℝ)^21
          rw [show |(45471283/50000000 : ℝ)|=(45471283/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 45471283 50000000 1086532076723 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(23324257/100000000 : ℝ)|^31≤(1166175523557/10000000000000 : ℝ)^21
          rw [show |(23324257/100000000 : ℝ)|=(23324257/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 23324257 100000000 1166175523557 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-2795081/50000000 : ℝ)|^31≤(141566279741/10000000000000 : ℝ)^21
          rw [show |(-2795081/50000000 : ℝ)|=(2795081/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2795081 50000000 141566279741 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (1383097/50000000 : ℝ)*(X 2 0)+(62315843/100000000 : ℝ)*(X 2 1)+(62315843/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(1383097/50000000 : ℝ),(62315843/100000000 : ℝ),(62315843/100000000 : ℝ)] ![(50109721033/10000000000000 : ℝ),(4974944317399/10000000000000 : ℝ),(4974944317399/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(1383097/50000000 : ℝ)|^31≤(50109721033/10000000000000 : ℝ)^21
          rw [show |(1383097/50000000 : ℝ)|=(1383097/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1383097 50000000 50109721033 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(62315843/100000000 : ℝ)|^31≤(4974944317399/10000000000000 : ℝ)^21
          rw [show |(62315843/100000000 : ℝ)|=(62315843/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62315843 100000000 4974944317399 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(62315843/100000000 : ℝ)|^31≤(4974944317399/10000000000000 : ℝ)^21
          rw [show |(62315843/100000000 : ℝ)|=(62315843/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62315843 100000000 4974944317399 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-18482211/25000000 : ℝ)*(X 0 0)+(18380383/100000000 : ℝ)*(X 0 1)+(-41983807/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-18482211/25000000 : ℝ),(18380383/100000000 : ℝ),(-41983807/100000000 : ℝ)] ![(320121140541/500000000000 : ℝ),(8204407119/100000000000 : ℝ),(347141855781/1250000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-18482211/25000000 : ℝ)|^31≤(320121140541/500000000000 : ℝ)^21
          rw [show |(-18482211/25000000 : ℝ)|=(18482211/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 18482211 25000000 320121140541 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(18380383/100000000 : ℝ)|^31≤(8204407119/100000000000 : ℝ)^21
          rw [show |(18380383/100000000 : ℝ)|=(18380383/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 18380383 100000000 8204407119 100000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-41983807/100000000 : ℝ)|^31≤(347141855781/1250000000000 : ℝ)^21
          rw [show |(-41983807/100000000 : ℝ)|=(41983807/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 41983807 100000000 347141855781 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (48605331/50000000 : ℝ)*(X 1 0)+(11089023/100000000 : ℝ)*(X 1 1)+(-1479377/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(48605331/50000000 : ℝ),(11089023/100000000 : ℝ),(-1479377/100000000 : ℝ)] ![(9590988652783/10000000000000 : ℝ),(389117320321/10000000000000 : ℝ),(4973107569/2500000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(48605331/50000000 : ℝ)|^31≤(9590988652783/10000000000000 : ℝ)^21
          rw [show |(48605331/50000000 : ℝ)|=(48605331/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 48605331 50000000 9590988652783 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(11089023/100000000 : ℝ)|^31≤(389117320321/10000000000000 : ℝ)^21
          rw [show |(11089023/100000000 : ℝ)|=(11089023/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11089023 100000000 389117320321 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1479377/100000000 : ℝ)|^31≤(4973107569/2500000000000 : ℝ)^21
          rw [show |(-1479377/100000000 : ℝ)|=(1479377/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1479377 100000000 4973107569 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h120 : (1527971/25000000 : ℝ)*(X 0 0)+(17327607/25000000 : ℝ)*(X 0 1)+(-53916443/100000000 : ℝ)*(X 0 2)+(1527971/25000000 : ℝ)*(X 1 0)+(17327607/25000000 : ℝ)*(X 1 1)+(-53916443/100000000 : ℝ)*(X 1 2)+(1527971/25000000 : ℝ)*(X 2 0)+(17327607/25000000 : ℝ)*(X 2 1)+(-53916443/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(1527971/25000000 : ℝ),(17327607/25000000 : ℝ),(-53916443/100000000 : ℝ)] ![(161496549331/10000000000000 : ℝ),(5820876445377/10000000000000 : ℝ),(4017625382807/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(1527971/25000000 : ℝ)|^31≤(161496549331/10000000000000 : ℝ)^21
          rw [show |(1527971/25000000 : ℝ)|=(1527971/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1527971 25000000 161496549331 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(17327607/25000000 : ℝ)|^31≤(5820876445377/10000000000000 : ℝ)^21
          rw [show |(17327607/25000000 : ℝ)|=(17327607/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 17327607 25000000 5820876445377 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-53916443/100000000 : ℝ)|^31≤(4017625382807/10000000000000 : ℝ)^21
          rw [show |(-53916443/100000000 : ℝ)|=(53916443/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 53916443 100000000 4017625382807 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h121 : (-449619/800000 : ℝ)*(X 0 0)+(16182191/50000000 : ℝ)*(X 0 1)+(-52262951/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-449619/800000 : ℝ),(16182191/50000000 : ℝ),(-52262951/100000000 : ℝ)] ![(4271596527031/10000000000000 : ℝ),(1891324470719/10000000000000 : ℝ),(767415481963/2000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-449619/800000 : ℝ)|^31≤(4271596527031/10000000000000 : ℝ)^21
          rw [show |(-449619/800000 : ℝ)|=(449619/800000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 449619 800000 4271596527031 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(16182191/50000000 : ℝ)|^31≤(1891324470719/10000000000000 : ℝ)^21
          rw [show |(16182191/50000000 : ℝ)|=(16182191/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 16182191 50000000 1891324470719 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-52262951/100000000 : ℝ)|^31≤(767415481963/2000000000000 : ℝ)^21
          rw [show |(-52262951/100000000 : ℝ)|=(52262951/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 52262951 100000000 767415481963 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h122 : (49722471/50000000 : ℝ)*(X 1 0)+(3525829/100000000 : ℝ)*(X 1 1)+(-234199/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(49722471/50000000 : ℝ),(3525829/100000000 : ℝ),(-234199/25000000 : ℝ)] ![(9918171257219/10000000000000 : ℝ),(140026723/19531250000 : ℝ),(10133552167/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(49722471/50000000 : ℝ)|^31≤(9918171257219/10000000000000 : ℝ)^21
          rw [show |(49722471/50000000 : ℝ)|=(49722471/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49722471 50000000 9918171257219 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3525829/100000000 : ℝ)|^31≤(140026723/19531250000 : ℝ)^21
          rw [show |(3525829/100000000 : ℝ)|=(3525829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3525829 100000000 140026723 19531250000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-234199/25000000 : ℝ)|^31≤(10133552167/10000000000000 : ℝ)^21
          rw [show |(-234199/25000000 : ℝ)|=(234199/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 234199 25000000 10133552167 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h123 : (6886317/50000000 : ℝ)*(X 2 0)+(14412351/100000000 : ℝ)*(X 2 1)+(46173711/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(6886317/50000000 : ℝ),(14412351/100000000 : ℝ),(46173711/50000000 : ℝ)] ![(133956907673/2500000000000 : ℝ),(572970640259/10000000000000 : ℝ),(4445600043409/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(6886317/50000000 : ℝ)|^31≤(133956907673/2500000000000 : ℝ)^21
          rw [show |(6886317/50000000 : ℝ)|=(6886317/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6886317 50000000 133956907673 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(14412351/100000000 : ℝ)|^31≤(572970640259/10000000000000 : ℝ)^21
          rw [show |(14412351/100000000 : ℝ)|=(14412351/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 14412351 100000000 572970640259 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(46173711/50000000 : ℝ)|^31≤(4445600043409/5000000000000 : ℝ)^21
          rw [show |(46173711/50000000 : ℝ)|=(46173711/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 46173711 50000000 4445600043409 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h125 : (-7944937/12500000 : ℝ)*(X 0 0)+(21584479/100000000 : ℝ)*(X 0 1)+(-52268843/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-7944937/12500000 : ℝ),(21584479/100000000 : ℝ),(-52268843/100000000 : ℝ)] ![(160068866191/312500000000 : ℝ),(208015704099/2000000000000 : ℝ),(3837716001747/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-7944937/12500000 : ℝ)|^31≤(160068866191/312500000000 : ℝ)^21
          rw [show |(-7944937/12500000 : ℝ)|=(7944937/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7944937 12500000 160068866191 312500000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(21584479/100000000 : ℝ)|^31≤(208015704099/2000000000000 : ℝ)^21
          rw [show |(21584479/100000000 : ℝ)|=(21584479/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21584479 100000000 208015704099 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-52268843/100000000 : ℝ)|^31≤(3837716001747/10000000000000 : ℝ)^21
          rw [show |(-52268843/100000000 : ℝ)|=(52268843/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 52268843 100000000 3837716001747 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h126 : (49051119/50000000 : ℝ)*(X 1 0)+(1932081/25000000 : ℝ)*(X 1 1)+(-55633/2000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(49051119/50000000 : ℝ),(1932081/25000000 : ℝ),(-55633/2000000 : ℝ)] ![(2430281059881/2500000000000 : ℝ),(228350591319/10000000000000 : ℝ),(1010471663/200000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(49051119/50000000 : ℝ)|^31≤(2430281059881/2500000000000 : ℝ)^21
          rw [show |(49051119/50000000 : ℝ)|=(49051119/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49051119 50000000 2430281059881 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1932081/25000000 : ℝ)|^31≤(228350591319/10000000000000 : ℝ)^21
          rw [show |(1932081/25000000 : ℝ)|=(1932081/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1932081 25000000 228350591319 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-55633/2000000 : ℝ)|^31≤(1010471663/200000000000 : ℝ)^21
          rw [show |(-55633/2000000 : ℝ)|=(55633/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 55633 2000000 1010471663 200000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h127 : (-739141/50000000 : ℝ)*(X 2 0)+(6944703/50000000 : ℝ)*(X 2 1)+(24038653/25000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-739141/50000000 : ℝ),(6944703/50000000 : ℝ),(24038653/25000000 : ℝ)] ![(9935349407/5000000000000 : ℝ),(135636886319/2500000000000 : ℝ),(943758015027/1000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-739141/50000000 : ℝ)|^31≤(9935349407/5000000000000 : ℝ)^21
          rw [show |(-739141/50000000 : ℝ)|=(739141/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 739141 50000000 9935349407 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6944703/50000000 : ℝ)|^31≤(135636886319/2500000000000 : ℝ)^21
          rw [show |(6944703/50000000 : ℝ)|=(6944703/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6944703 50000000 135636886319 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(24038653/25000000 : ℝ)|^31≤(943758015027/1000000000000 : ℝ)^21
          rw [show |(24038653/25000000 : ℝ)|=(24038653/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 24038653 25000000 943758015027 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h131 : (-4001057/50000000 : ℝ)*(X 2 0)+(11244613/50000000 : ℝ)*(X 2 1)+(90675011/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-4001057/50000000 : ℝ),(11244613/50000000 : ℝ),(90675011/100000000 : ℝ)] ![(240392699391/10000000000000 : ℝ),(221014586539/2000000000000 : ℝ),(54090829601/62500000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-4001057/50000000 : ℝ)|^31≤(240392699391/10000000000000 : ℝ)^21
          rw [show |(-4001057/50000000 : ℝ)|=(4001057/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4001057 50000000 240392699391 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(11244613/50000000 : ℝ)|^31≤(221014586539/2000000000000 : ℝ)^21
          rw [show |(11244613/50000000 : ℝ)|=(11244613/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11244613 50000000 221014586539 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(90675011/100000000 : ℝ)|^31≤(54090829601/62500000000 : ℝ)^21
          rw [show |(90675011/100000000 : ℝ)|=(90675011/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 90675011 100000000 54090829601 62500000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h135 : (-2185757/100000000 : ℝ)*(X 2 0)+(22368399/100000000 : ℝ)*(X 2 1)+(2304653/2500000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-2185757/100000000 : ℝ),(22368399/100000000 : ℝ),(2304653/2500000 : ℝ)] ![(35394526393/10000000000000 : ℝ),(274079935479/2500000000000 : ℝ),(4434142089861/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-2185757/100000000 : ℝ)|^31≤(35394526393/10000000000000 : ℝ)^21
          rw [show |(-2185757/100000000 : ℝ)|=(2185757/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2185757 100000000 35394526393 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(22368399/100000000 : ℝ)|^31≤(274079935479/2500000000000 : ℝ)^21
          rw [show |(22368399/100000000 : ℝ)|=(22368399/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 22368399 100000000 274079935479 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2304653/2500000 : ℝ)|^31≤(4434142089861/5000000000000 : ℝ)^21
          rw [show |(2304653/2500000 : ℝ)|=(2304653/2500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2304653 2500000 4434142089861 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  by_cases hcut0 : V0 ≤ (1/2 : ℝ)*M0
  · by_cases hcut1 : U1 ≤ (1/2 : ℝ)*M1
    · have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
        have hh := hL1
        simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-128598727171/2500000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-128598727171/2500000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
        have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
          hL0 hH0 hL1 hcut0
        change P 0 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u7 : (1/2 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(1/2 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ 0 := by
        have hh := hcut1
        simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u10 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(-20020955763/250000000000 : ℝ)*(X 0 1)+(3717543349/50000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(-20020955763/250000000000 : ℝ)*(X 2 1)+(3717543349/50000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
        have hh := chart_rectangle_1 hpa X orders signs hx 1 hM1
          hL2 hcut1 hL3 hH3
        change P 1 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u15 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(-2599210498949/10000000000000 : ℝ)*(X 0 1)+(10000000000001/10000000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(10000000000001/10000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
        have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
          hL4 hH4 hL5 hH5
        change P 2 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (842134287540785409/250000000000000000 : ℝ) := by
        linear_combination (40139871/50000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(948229/25000000 : ℝ)*u7+(27331/25000 : ℝ)*u10+(27331/25000 : ℝ)*u15+(36788841/100000000 : ℝ)*h34+(14174129/50000000 : ℝ)*h60+(380957/3125000 : ℝ)*h81+(34862901/100000000 : ℝ)*h112+(35316983/25000000 : ℝ)*h113+(23924431/20000000 : ℝ)*h114+(7805479/100000000 : ℝ)*h117+(21010673/100000000 : ℝ)*h118+(9063901/12500000 : ℝ)*h127+(19886681/50000000 : ℝ)*h135+(11228457/10000000 : ℝ)*f.sum+(259479589/62500000000000000 : ℝ)*((hB.1 0 0).1)+(55968189/250000000000000000 : ℝ)*((hB.1 0 1).2)+(241679619/250000000000000000 : ℝ)*((hB.1 0 2).2)+(264631453/125000000000000000 : ℝ)*((hB.1 1 0).2)+(379032263/250000000000000000 : ℝ)*((hB.1 1 1).2)+(371827327/250000000000000000 : ℝ)*((hB.1 1 2).1)+(9926623/5000000000000000 : ℝ)*((hB.1 2 0).1)+(2689991/62500000000000000 : ℝ)*((hB.1 2 1).2)+(1057482029/250000000000000000 : ℝ)*((hB.1 2 2).2)
      linarith only [result,f.failure]
    · have hcut1Lower : (1/2 : ℝ)*M1 ≤ U1 := (lt_of_not_ge hcut1).le
      have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
        have hh := hL1
        simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-128598727171/2500000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-128598727171/2500000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
        have hh := chart_rectangle_0 hpa X orders signs hx 0 hM0
          hL0 hH0 hL1 hcut0
        change P 0 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u10 : (7121851197247/10000000000000 : ℝ)*(X 0 0)+(-1639283959007/2500000000000 : ℝ)*(X 0 1)+(3717543349/50000000000 : ℝ)*(X 0 2)+(7121851197247/10000000000000 : ℝ)*(X 2 0)+(-1639283959007/2500000000000 : ℝ)*(X 2 1)+(3717543349/50000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
        have hh := chart_rectangle_3 hpa X orders signs hx 1 hM1
          hcut1Lower hH2 hL3 hH3
        change P 1 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u16 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(-2599210498949/10000000000000 : ℝ)*(X 0 1)+(10000000000001/10000000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(10000000000001/10000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
        have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
          hL4 hH4 hL5 hH5
        change P 2 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1774108572367155720777/500000000000000000000 : ℝ) := by
        linear_combination (25920123/50000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(5150401/10000000 : ℝ)*u10+(96941657/100000000 : ℝ)*u16+(1434313/12500000 : ℝ)*h34+(5065767/100000000 : ℝ)*h60+(5173909/100000000 : ℝ)*h81+(5781999/10000000 : ℝ)*h85+(12382343/100000000 : ℝ)*h88+(4661593/12500000 : ℝ)*h115+(35538693/50000000 : ℝ)*h120+(110277/625000 : ℝ)*h121+(30834917/25000000 : ℝ)*h122+(34299407/50000000 : ℝ)*h123+(22420817/20000000 : ℝ)*h125+(118273901/100000000 : ℝ)*f.sum+(580906574931/200000000000000000000 : ℝ)*((hB.1 0 0).2)+(5201574998727/1000000000000000000000 : ℝ)*((hB.1 0 1).1)+(2137220998407/1000000000000000000000 : ℝ)*((hB.1 0 2).1)+(15920976473/8000000000000000000 : ℝ)*((hB.1 1 0).2)+(1059584705507/1000000000000000000000 : ℝ)*((hB.1 1 1).1)+(7154954725657/1000000000000000000000 : ℝ)*((hB.1 1 2).1)+(138217573647/100000000000000000000 : ℝ)*((hB.1 2 0).1)+(386659122061/50000000000000000000 : ℝ)*((hB.1 2 1).1)+(34725687763/4000000000000000000 : ℝ)*((hB.1 2 2).1)
      linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M0 ≤ V0 := (lt_of_not_ge hcut0).le
    have u1 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hH0
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u2 : (1/2 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2)+(1/2 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hcut0Lower
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-7121851197247/10000000000000 : ℝ)*(X 1 0)+(-2084234503131/5000000000000 : ℝ)*(X 1 1)+(-1566087749783/5000000000000 : ℝ)*(X 1 2)+(-7121851197247/10000000000000 : ℝ)*(X 2 0)+(-2084234503131/5000000000000 : ℝ)*(X 2 1)+(-1566087749783/5000000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_4 hpa X orders signs hx 0 hM0
        hL0 hH0 hcut0Lower hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(-2599210498949/10000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(-2599210498949/10000000000000 : ℝ)*(X 0 1)+(10000000000001/10000000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(10000000000001/10000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
        hL4 hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (4126034375416851303/1250000000000000000 : ℝ) := by
      linear_combination (15992513/50000000 : ℝ)*u1+(18920749/50000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(27331/25000 : ℝ)*u9+(11460389/12500000 : ℝ)*u14+(46175847/100000000 : ℝ)*h34+(1840301/50000000 : ℝ)*h81+(2205111/12500000 : ℝ)*h88+(12015947/100000000 : ℝ)*h95+(7236653/20000000 : ℝ)*h112+(55719783/50000000 : ℝ)*h113+(19424979/50000000 : ℝ)*h118+(44763859/100000000 : ℝ)*h121+(71177621/100000000 : ℝ)*h126+(10046343/12500000 : ℝ)*h131+(110027579/100000000 : ℝ)*f.sum+(4284875387/1000000000000000000 : ℝ)*((hB.1 0 0).1)+(359208278161/125000000000000000000 : ℝ)*((hB.1 0 1).2)+(1159460947889/125000000000000000000 : ℝ)*((hB.1 0 2).1)+(300752573/200000000000000000 : ℝ)*((hB.1 1 0).2)+(659187204661/125000000000000000000 : ℝ)*((hB.1 1 1).2)+(529134024889/125000000000000000000 : ℝ)*((hB.1 1 2).1)+(80999913/125000000000000000 : ℝ)*((hB.1 2 0).2)+(108071577/31250000000000000 : ℝ)*((hB.1 2 1).2)+(59176313/31250000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).1)
    linarith only [result,f.failure]

theorem exclude300DoubleSmall100WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![true,false,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h77 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h86 : (1 : ℝ)*(N 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 2]
  have h94 : (1 : ℝ)*(X 2 0)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h109 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := signed_main_le_norm hp₁ X orders signs 2
    change _ ≤ P 2 at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (29380179/50000000 : ℝ)*(X 0 0)+(-19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(29380179/50000000 : ℝ)*(X 1 0)+(-19224159/100000000 : ℝ)*(X 1 1)+(-29380179/50000000 : ℝ)*(X 1 2)+(29380179/50000000 : ℝ)*(X 2 0)+(-19224159/100000000 : ℝ)*(X 2 1)+(-29380179/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29380179/50000000 : ℝ),(-19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (19224159/100000000 : ℝ)*(X 0 0)+(-29380179/50000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(19224159/100000000 : ℝ),(-29380179/50000000 : ℝ),(-29380179/50000000 : ℝ)] ![(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (-19224159/100000000 : ℝ)*(X 1 0)+(29380179/50000000 : ℝ)*(X 1 1)+(-29380179/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-19224159/100000000 : ℝ),(29380179/50000000 : ℝ),(-29380179/50000000 : ℝ)] ![(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-2026581/10000000 : ℝ)*(X 0 0)+(-12772409/25000000 : ℝ)*(X 0 1)+(-65392399/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-2026581/10000000 : ℝ),(-12772409/25000000 : ℝ),(-65392399/100000000 : ℝ)] ![(118457232709/1250000000000 : ℝ),(3710595979147/10000000000000 : ℝ),(534174452147/1000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-2026581/10000000 : ℝ)|^31≤(118457232709/1250000000000 : ℝ)^21
          rw [show |(-2026581/10000000 : ℝ)|=(2026581/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2026581 10000000 118457232709 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-12772409/25000000 : ℝ)|^31≤(3710595979147/10000000000000 : ℝ)^21
          rw [show |(-12772409/25000000 : ℝ)|=(12772409/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12772409 25000000 3710595979147 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-65392399/100000000 : ℝ)|^31≤(534174452147/1000000000000 : ℝ)^21
          rw [show |(-65392399/100000000 : ℝ)|=(65392399/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 65392399 100000000 534174452147 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (2026581/10000000 : ℝ)*(X 1 0)+(12772409/25000000 : ℝ)*(X 1 1)+(-65392399/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2026581/10000000 : ℝ),(12772409/25000000 : ℝ),(-65392399/100000000 : ℝ)] ![(118457232709/1250000000000 : ℝ),(3710595979147/10000000000000 : ℝ),(534174452147/1000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2026581/10000000 : ℝ)|^31≤(118457232709/1250000000000 : ℝ)^21
          rw [show |(2026581/10000000 : ℝ)|=(2026581/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2026581 10000000 118457232709 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(12772409/25000000 : ℝ)|^31≤(3710595979147/10000000000000 : ℝ)^21
          rw [show |(12772409/25000000 : ℝ)|=(12772409/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12772409 25000000 3710595979147 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-65392399/100000000 : ℝ)|^31≤(534174452147/1000000000000 : ℝ)^21
          rw [show |(-65392399/100000000 : ℝ)|=(65392399/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 65392399 100000000 534174452147 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h120 : (16075157/20000000 : ℝ)*(X 0 0)+(53327/10000000 : ℝ)*(X 0 1)+(-41727213/100000000 : ℝ)*(X 0 2)+(16075157/20000000 : ℝ)*(X 1 0)+(53327/10000000 : ℝ)*(X 1 1)+(-41727213/100000000 : ℝ)*(X 1 2)+(16075157/20000000 : ℝ)*(X 2 0)+(53327/10000000 : ℝ)*(X 2 1)+(-41727213/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(16075157/20000000 : ℝ),(53327/10000000 : ℝ),(-41727213/100000000 : ℝ)] ![(1448694329271/2000000000000 : ℝ),(4411040391/10000000000000 : ℝ),(2752115789337/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(16075157/20000000 : ℝ)|^31≤(1448694329271/2000000000000 : ℝ)^21
          rw [show |(16075157/20000000 : ℝ)|=(16075157/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 16075157 20000000 1448694329271 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(53327/10000000 : ℝ)|^31≤(4411040391/10000000000000 : ℝ)^21
          rw [show |(53327/10000000 : ℝ)|=(53327/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 53327 10000000 4411040391 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-41727213/100000000 : ℝ)|^31≤(2752115789337/10000000000000 : ℝ)^21
          rw [show |(-41727213/100000000 : ℝ)|=(41727213/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 41727213 100000000 2752115789337 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h122 : (-67379/100000000 : ℝ)*(X 1 0)+(4768303/12500000 : ℝ)*(X 1 1)+(-20738511/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-67379/100000000 : ℝ),(4768303/12500000 : ℝ),(-20738511/25000000 : ℝ)] ![(104056249/5000000000000 : ℝ),(2410716456047/10000000000000 : ℝ),(7589073919877/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-67379/100000000 : ℝ)|^31≤(104056249/5000000000000 : ℝ)^21
          rw [show |(-67379/100000000 : ℝ)|=(67379/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 67379 100000000 104056249 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4768303/12500000 : ℝ)|^31≤(2410716456047/10000000000000 : ℝ)^21
          rw [show |(4768303/12500000 : ℝ)|=(4768303/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4768303 12500000 2410716456047 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-20738511/25000000 : ℝ)|^31≤(7589073919877/10000000000000 : ℝ)^21
          rw [show |(-20738511/25000000 : ℝ)|=(20738511/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 20738511 25000000 7589073919877 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h124 : (93952327/100000000 : ℝ)*(X 0 0)+(-19270397/100000000 : ℝ)*(X 0 2)+(93952327/100000000 : ℝ)*(X 1 0)+(-19270397/100000000 : ℝ)*(X 1 2)+(93952327/100000000 : ℝ)*(X 2 0)+(-19270397/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(93952327/100000000 : ℝ),(0 : ℝ),(-19270397/100000000 : ℝ)] ![(456012108413/500000000000 : ℝ),(1/10000000000000 : ℝ),(439878170367/5000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(93952327/100000000 : ℝ)|^31≤(456012108413/500000000000 : ℝ)^21
          rw [show |(93952327/100000000 : ℝ)|=(93952327/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 93952327 100000000 456012108413 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(0 : ℝ)|^31≤(1/10000000000000 : ℝ)^21
          rw [show |(0 : ℝ)|=(0 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 0 1 1 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-19270397/100000000 : ℝ)|^31≤(439878170367/5000000000000 : ℝ)^21
          rw [show |(-19270397/100000000 : ℝ)|=(19270397/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19270397 100000000 439878170367 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h125 : (-14627/50000000 : ℝ)*(X 0 0)+(-11154581/100000000 : ℝ)*(X 0 1)+(-97323447/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-14627/50000000 : ℝ),(-11154581/100000000 : ℝ),(-97323447/100000000 : ℝ)] ![(2429273/400000000000 : ℝ),(39251799927/1000000000000 : ℝ),(1921483924147/2000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-14627/50000000 : ℝ)|^31≤(2429273/400000000000 : ℝ)^21
          rw [show |(-14627/50000000 : ℝ)|=(14627/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 14627 50000000 2429273 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-11154581/100000000 : ℝ)|^31≤(39251799927/1000000000000 : ℝ)^21
          rw [show |(-11154581/100000000 : ℝ)|=(11154581/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11154581 100000000 39251799927 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-97323447/100000000 : ℝ)|^31≤(1921483924147/2000000000000 : ℝ)^21
          rw [show |(-97323447/100000000 : ℝ)|=(97323447/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 97323447 100000000 1921483924147 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h127 : (93952327/100000000 : ℝ)*(X 2 0)+(19270397/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(93952327/100000000 : ℝ),(0 : ℝ),(19270397/100000000 : ℝ)] ![(456012108413/500000000000 : ℝ),(1/10000000000000 : ℝ),(439878170367/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(93952327/100000000 : ℝ)|^31≤(456012108413/500000000000 : ℝ)^21
          rw [show |(93952327/100000000 : ℝ)|=(93952327/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 93952327 100000000 456012108413 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(0 : ℝ)|^31≤(1/10000000000000 : ℝ)^21
          rw [show |(0 : ℝ)|=(0 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 0 1 1 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(19270397/100000000 : ℝ)|^31≤(439878170367/5000000000000 : ℝ)^21
          rw [show |(19270397/100000000 : ℝ)|=(19270397/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19270397 100000000 439878170367 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h130 : (1069033/25000000 : ℝ)*(X 1 0)+(57460297/100000000 : ℝ)*(X 1 1)+(-66626293/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(1069033/25000000 : ℝ),(57460297/100000000 : ℝ),(-66626293/100000000 : ℝ)] ![(23829267059/2500000000000 : ℝ),(2206739864219/5000000000000 : ℝ),(2745600801609/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(1069033/25000000 : ℝ)|^31≤(23829267059/2500000000000 : ℝ)^21
          rw [show |(1069033/25000000 : ℝ)|=(1069033/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1069033 25000000 23829267059 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(57460297/100000000 : ℝ)|^31≤(2206739864219/5000000000000 : ℝ)^21
          rw [show |(57460297/100000000 : ℝ)|=(57460297/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 57460297 100000000 2206739864219 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-66626293/100000000 : ℝ)|^31≤(2745600801609/5000000000000 : ℝ)^21
          rw [show |(-66626293/100000000 : ℝ)|=(66626293/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 66626293 100000000 2745600801609 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h131 : (49088631/50000000 : ℝ)*(X 2 0)+(8611443/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(49088631/50000000 : ℝ),(0 : ℝ),(8611443/100000000 : ℝ)] ![(9732100622547/10000000000000 : ℝ),(1/10000000000000 : ℝ),(6697446307/250000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(49088631/50000000 : ℝ)|^31≤(9732100622547/10000000000000 : ℝ)^21
          rw [show |(49088631/50000000 : ℝ)|=(49088631/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49088631 50000000 9732100622547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(0 : ℝ)|^31≤(1/10000000000000 : ℝ)^21
          rw [show |(0 : ℝ)|=(0 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 0 1 1 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(8611443/100000000 : ℝ)|^31≤(6697446307/250000000000 : ℝ)^21
          rw [show |(8611443/100000000 : ℝ)|=(8611443/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8611443 100000000 6697446307 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h133 : (144149/50000000 : ℝ)*(X 0 0)+(-10517991/100000000 : ℝ)*(X 0 1)+(-12191919/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(144149/50000000 : ℝ),(-10517991/100000000 : ℝ),(-12191919/12500000 : ℝ)] ![(1779272251/10000000000000 : ℝ),(71980772361/2000000000000 : ℝ),(602394706837/625000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(144149/50000000 : ℝ)|^31≤(1779272251/10000000000000 : ℝ)^21
          rw [show |(144149/50000000 : ℝ)|=(144149/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 144149 50000000 1779272251 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-10517991/100000000 : ℝ)|^31≤(71980772361/2000000000000 : ℝ)^21
          rw [show |(-10517991/100000000 : ℝ)|=(10517991/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10517991 100000000 71980772361 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-12191919/12500000 : ℝ)|^31≤(602394706837/625000000000 : ℝ)^21
          rw [show |(-12191919/12500000 : ℝ)|=(12191919/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12191919 12500000 602394706837 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h135 : (99425639/100000000 : ℝ)*(X 2 0)+(-512943/100000000 : ℝ)*(X 2 1)+(3813817/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(99425639/100000000 : ℝ),(-512943/100000000 : ℝ),(3813817/100000000 : ℝ)] ![(9915329440653/10000000000000 : ℝ),(833020753/2000000000000 : ℝ),(80503900301/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(99425639/100000000 : ℝ)|^31≤(9915329440653/10000000000000 : ℝ)^21
          rw [show |(99425639/100000000 : ℝ)|=(99425639/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 99425639 100000000 9915329440653 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-512943/100000000 : ℝ)|^31≤(833020753/2000000000000 : ℝ)^21
          rw [show |(-512943/100000000 : ℝ)|=(512943/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 512943 100000000 833020753 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3813817/100000000 : ℝ)|^31≤(80503900301/10000000000000 : ℝ)^21
          rw [show |(3813817/100000000 : ℝ)|=(3813817/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3813817 100000000 80503900301 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h142 : (-1765181/50000000 : ℝ)*(X 1 0)+(2790673/6250000 : ℝ)*(X 1 1)+(-3883617/5000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-1765181/50000000 : ℝ),(2790673/6250000 : ℝ),(-3883617/5000000 : ℝ)] ![(14365957847/2000000000000 : ℝ),(3041450874841/10000000000000 : ℝ),(3443358913197/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-1765181/50000000 : ℝ)|^31≤(14365957847/2000000000000 : ℝ)^21
          rw [show |(-1765181/50000000 : ℝ)|=(1765181/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1765181 50000000 14365957847 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2790673/6250000 : ℝ)|^31≤(3041450874841/10000000000000 : ℝ)^21
          rw [show |(2790673/6250000 : ℝ)|=(2790673/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2790673 6250000 3041450874841 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3883617/5000000 : ℝ)|^31≤(3443358913197/5000000000000 : ℝ)^21
          rw [show |(-3883617/5000000 : ℝ)|=(3883617/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3883617 5000000 3443358913197 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h144 : (-21509/20000000 : ℝ)*(X 0 0)+(-1598653/20000000 : ℝ)*(X 0 1)+(-49182493/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-21509/20000000 : ℝ),(-1598653/20000000 : ℝ),(-49182493/50000000 : ℝ)] ![(6484579/156250000000 : ℝ),(120000190463/5000000000000 : ℝ),(1951916614921/2000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-21509/20000000 : ℝ)|^31≤(6484579/156250000000 : ℝ)^21
          rw [show |(-21509/20000000 : ℝ)|=(21509/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21509 20000000 6484579 156250000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1598653/20000000 : ℝ)|^31≤(120000190463/5000000000000 : ℝ)^21
          rw [show |(-1598653/20000000 : ℝ)|=(1598653/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1598653 20000000 120000190463 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-49182493/50000000 : ℝ)|^31≤(1951916614921/2000000000000 : ℝ)^21
          rw [show |(-49182493/50000000 : ℝ)|=(49182493/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49182493 50000000 1951916614921 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h156 : (-2537/20000000 : ℝ)*(X 0 0)+(-1573831/20000000 : ℝ)*(X 0 1)+(-98405113/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-2537/20000000 : ℝ),(-1573831/20000000 : ℝ),(-98405113/100000000 : ℝ)] ![(8844729/5000000000000 : ℝ),(29314979097/1250000000000 : ℝ),(2441365209159/2500000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-2537/20000000 : ℝ)|^31≤(8844729/5000000000000 : ℝ)^21
          rw [show |(-2537/20000000 : ℝ)|=(2537/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2537 20000000 8844729 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1573831/20000000 : ℝ)|^31≤(29314979097/1250000000000 : ℝ)^21
          rw [show |(-1573831/20000000 : ℝ)|=(1573831/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1573831 20000000 29314979097 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-98405113/100000000 : ℝ)|^31≤(2441365209159/2500000000000 : ℝ)^21
          rw [show |(-98405113/100000000 : ℝ)|=(98405113/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 98405113 100000000 2441365209159 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  by_cases hcut0 : U1 ≤ (1/2 : ℝ)*M1
  · by_cases hcut1 : U0 ≤ (1/2 : ℝ)*M0
    · have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-20020955763/250000000000 : ℝ)*(X 1 1)+(-3717543349/50000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-20020955763/250000000000 : ℝ)*(X 2 1)+(-3717543349/50000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
        have hh := chart_rectangle_1 hpa X orders signs hx 0 hM0
          hL0 hcut1 hL1 hH1
        change P 0 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u9 : (-10000000000001/10000000000000 : ℝ)*(X 0 0)+(20020955763/250000000000 : ℝ)*(X 0 1)+(3717543349/50000000000 : ℝ)*(X 0 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(20020955763/250000000000 : ℝ)*(X 2 1)+(3717543349/50000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
        have hh := chart_rectangle_1 hpa X orders signs hx 1 hM1
          hL2 hcut0 hL3 hH3
        change P 1 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u14 : (2599210498949/10000000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(10000000000001/10000000000000 : ℝ)*(X 0 2)+(2599210498949/10000000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(10000000000001/10000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
        have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
          hL4 hH4 hL5 hH5
        change P 2 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (35390074981448481393/10000000000000000000 : ℝ) := by
        linear_combination (27331/25000 : ℝ)*u4+(27331/25000 : ℝ)*u9+(118352653/50000000 : ℝ)*u14+(4304319/100000000 : ℝ)*h0+(987979/20000000 : ℝ)*h55+(13238159/20000000 : ℝ)*h77+(987979/20000000 : ℝ)*h81+(104304319/100000000 : ℝ)*h86+(27331/12500 : ℝ)*h94+(47831753/100000000 : ℝ)*h107+(63690653/50000000 : ℝ)*h109+(24076443/50000000 : ℝ)*h122+(9456271/50000000 : ℝ)*h144+(95431139/100000000 : ℝ)*h156+(114343681/100000000 : ℝ)*f.sum+(1410367050303/500000000000000000000 : ℝ)*((hB.1 0 0).2)+(9665326269/4000000000000000000 : ℝ)*((hB.1 0 1).1)+(1394679997347/500000000000000000000 : ℝ)*((hB.1 0 2).2)+(1409276500303/500000000000000000000 : ℝ)*((hB.1 1 0).2)+(16289114029/4000000000000000000 : ℝ)*((hB.1 1 1).1)+(2107038447347/500000000000000000000 : ℝ)*((hB.1 1 2).2)+(27331/125000000000000000 : ℝ)*((hB.1 2 0).2)
      linarith only [result,f.failure]
    · have hcut1Lower : (1/2 : ℝ)*M0 ≤ U0 := (lt_of_not_ge hcut1).le
      have u5 : (-2050406932893/2500000000000 : ℝ)*(X 1 0)+(-2198791383689/5000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-2050406932893/2500000000000 : ℝ)*(X 2 0)+(-2198791383689/5000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
        have hh := chart_rectangle_5 hpa X orders signs hx 0 hM0
          hcut1Lower hH0 hL1 hH1
        change P 0 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u8 : (1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 2) ≤ 0 := by
        have hh := hL3
        simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u10 : (-10000000000001/10000000000000 : ℝ)*(X 0 0)+(20020955763/250000000000 : ℝ)*(X 0 1)+(3717543349/50000000000 : ℝ)*(X 0 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(20020955763/250000000000 : ℝ)*(X 2 1)+(3717543349/50000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
        have hh := chart_rectangle_1 hpa X orders signs hx 1 hM1
          hL2 hcut0 hL3 hH3
        change P 1 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have u15 : (2599210498949/10000000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(10000000000001/10000000000000 : ℝ)*(X 0 2)+(2599210498949/10000000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(10000000000001/10000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
        have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
          hL4 hH4 hL5 hH5
        change P 2 ≤ _ at hh
        simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
        linarith only [hh]
      have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (26863842104020670043/7812500000000000000 : ℝ) := by
        linear_combination (94576647/100000000 : ℝ)*u5+(7259683/50000000 : ℝ)*u8+(27331/25000 : ℝ)*u10+(16470069/10000000 : ℝ)*u15+(14747353/100000000 : ℝ)*h59+(36668927/100000000 : ℝ)*h81+(80789617/100000000 : ℝ)*h86+(19137179/50000000 : ℝ)*h107+(5537669/10000000 : ℝ)*h109+(6509751/12500000 : ℝ)*h113+(3530147/20000000 : ℝ)*h114+(19210383/100000000 : ℝ)*h124+(195408673/100000000 : ℝ)*h127+(62541049/100000000 : ℝ)*h133+(48484161/50000000 : ℝ)*h142+(114619057/100000000 : ℝ)*f.sum+(227285324919/100000000000000000000 : ℝ)*((hB.1 0 0).2)+(1158083621/800000000000000000 : ℝ)*((hB.1 0 1).1)+(114293639931/100000000000000000000 : ℝ)*((hB.1 0 2).2)+(575485012137/500000000000000000000 : ℝ)*((hB.1 1 0).2)+(476646527333/500000000000000000000 : ℝ)*((hB.1 1 1).2)+(66646289931/100000000000000000000 : ℝ)*((hB.1 1 2).2)+(1955018480771/250000000000000000000 : ℝ)*((hB.1 2 0).2)+(230113619771/250000000000000000000 : ℝ)*((hB.1 2 1).1)+(635667/10000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 2).1)
      linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M1 ≤ U1 := (lt_of_not_ge hcut0).le
    have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u10 : (-2050406932893/2500000000000 : ℝ)*(X 0 0)+(2198791383689/5000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(-2050406932893/2500000000000 : ℝ)*(X 2 0)+(2198791383689/5000000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_5 hpa X orders signs hx 1 hM1
        hcut0Lower hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u15 : (2599210498949/10000000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(10000000000001/10000000000000 : ℝ)*(X 0 2)+(2599210498949/10000000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(10000000000001/10000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 2 hM2
        hL4 hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (440266491995487639/125000000000000000 : ℝ) := by
      linear_combination (6839/5000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(27331/25000 : ℝ)*u10+(27331/25000 : ℝ)*u15+(13433581/100000000 : ℝ)*h55+(26305437/50000000 : ℝ)*h86+(36353141/100000000 : ℝ)*h107+(15629903/50000000 : ℝ)*h112+(3164259/10000000 : ℝ)*h117+(51298357/100000000 : ℝ)*h118+(403233/2500000 : ℝ)*h120+(17152361/20000000 : ℝ)*h125+(33053019/50000000 : ℝ)*h130+(55421333/50000000 : ℝ)*h131+(59172603/100000000 : ℝ)*h135+(23480879/20000000 : ℝ)*f.sum+(1000065237/250000000000000000 : ℝ)*((hB.1 0 0).1)+(37334491/125000000000000000 : ℝ)*((hB.1 0 1).2)+(10306119/250000000000000000 : ℝ)*((hB.1 0 2).2)+(433948069/125000000000000000 : ℝ)*((hB.1 1 0).1)+(6545009/15625000000000000 : ℝ)*((hB.1 1 1).2)+(1628945169/250000000000000000 : ℝ)*((hB.1 1 2).2)+(349366369/125000000000000000 : ℝ)*((hB.1 2 0).2)+(87062303/31250000000000000 : ℝ)*((hB.1 2 1).1)+(83273019/10000000000000000 : ℝ)*((hB.1 2 2).2)
    linarith only [result,f.failure]

theorem exclude300DoubleSmall160WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,true],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h38 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(N 2)+(-1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    linarith only [f.reverse 0 1 2 (by decide) (by decide) (by decide)]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h115 : (-27137769/50000000 : ℝ)*(X 0 0)+(-59826281/100000000 : ℝ)*(X 0 1)+(24559069/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-27137769/50000000 : ℝ),(-59826281/100000000 : ℝ),(24559069/100000000 : ℝ)] ![(507148526139/1250000000000 : ℝ),(4684358284691/10000000000000 : ℝ),(1258451878099/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-27137769/50000000 : ℝ)|^31≤(507148526139/1250000000000 : ℝ)^21
          rw [show |(-27137769/50000000 : ℝ)|=(27137769/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 27137769 50000000 507148526139 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-59826281/100000000 : ℝ)|^31≤(4684358284691/10000000000000 : ℝ)^21
          rw [show |(-59826281/100000000 : ℝ)|=(59826281/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 59826281 100000000 4684358284691 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(24559069/100000000 : ℝ)|^31≤(1258451878099/10000000000000 : ℝ)^21
          rw [show |(24559069/100000000 : ℝ)|=(24559069/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 24559069 100000000 1258451878099 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h141 : (10237087/100000000 : ℝ)*(X 2 0)+(39832009/50000000 : ℝ)*(X 2 1)+(-489413/1250000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(10237087/100000000 : ℝ),(39832009/50000000 : ℝ),(-489413/1250000 : ℝ)] ![(172902719563/5000000000000 : ℝ),(714898211257/1000000000000 : ℝ),(501042179201/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(10237087/100000000 : ℝ)|^31≤(172902719563/5000000000000 : ℝ)^21
          rw [show |(10237087/100000000 : ℝ)|=(10237087/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10237087 100000000 172902719563 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(39832009/50000000 : ℝ)|^31≤(714898211257/1000000000000 : ℝ)^21
          rw [show |(39832009/50000000 : ℝ)|=(39832009/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 39832009 50000000 714898211257 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-489413/1250000 : ℝ)|^31≤(501042179201/2000000000000 : ℝ)^21
          rw [show |(-489413/1250000 : ℝ)|=(489413/1250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 489413 1250000 501042179201 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h143 : (1944581/2000000 : ℝ)*(X 1 0)+(-9/390625 : ℝ)*(X 1 1)+(1141899/10000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(1944581/2000000 : ℝ),(-9/390625 : ℝ),(1141899/10000000 : ℝ)] ![(959366687081/1000000000000 : ℝ),(142607/1000000000000 : ℝ),(406330081081/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(1944581/2000000 : ℝ)|^31≤(959366687081/1000000000000 : ℝ)^21
          rw [show |(1944581/2000000 : ℝ)|=(1944581/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1944581 2000000 959366687081 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-9/390625 : ℝ)|^31≤(142607/1000000000000 : ℝ)^21
          rw [show |(-9/390625 : ℝ)|=(9/390625 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9 390625 142607 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1141899/10000000 : ℝ)|^31≤(406330081081/10000000000000 : ℝ)^21
          rw [show |(1141899/10000000 : ℝ)|=(1141899/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1141899 10000000 406330081081 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h151 : (-2167971/4000000 : ℝ)*(X 0 0)+(-53410407/100000000 : ℝ)*(X 0 1)+(8372243/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-2167971/4000000 : ℝ),(-53410407/100000000 : ℝ),(8372243/25000000 : ℝ)] ![(506096947/1250000000 : ℝ),(990521570807/2500000000000 : ℝ),(1989136497317/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-2167971/4000000 : ℝ)|^31≤(506096947/1250000000 : ℝ)^21
          rw [show |(-2167971/4000000 : ℝ)|=(2167971/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2167971 4000000 506096947 1250000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-53410407/100000000 : ℝ)|^31≤(990521570807/2500000000000 : ℝ)^21
          rw [show |(-53410407/100000000 : ℝ)|=(53410407/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 53410407 100000000 990521570807 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(8372243/25000000 : ℝ)|^31≤(1989136497317/10000000000000 : ℝ)^21
          rw [show |(8372243/25000000 : ℝ)|=(8372243/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8372243 25000000 1989136497317 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h152 : (19256213/20000000 : ℝ)*(X 1 0)+(159503/12500000 : ℝ)*(X 1 1)+(6818879/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(19256213/20000000 : ℝ),(159503/12500000 : ℝ),(6818879/50000000 : ℝ)] ![(9455907429761/10000000000000 : ℝ),(15991413869/10000000000000 : ℝ),(528099586157/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(19256213/20000000 : ℝ)|^31≤(9455907429761/10000000000000 : ℝ)^21
          rw [show |(19256213/20000000 : ℝ)|=(19256213/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19256213 20000000 9455907429761 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(159503/12500000 : ℝ)|^31≤(15991413869/10000000000000 : ℝ)^21
          rw [show |(159503/12500000 : ℝ)|=(159503/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 159503 12500000 15991413869 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6818879/50000000 : ℝ)|^31≤(528099586157/10000000000000 : ℝ)^21
          rw [show |(6818879/50000000 : ℝ)|=(6818879/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6818879 50000000 528099586157 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h153 : (12485483/100000000 : ℝ)*(X 2 0)+(42642269/50000000 : ℝ)*(X 2 1)+(-29269439/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(12485483/100000000 : ℝ),(42642269/50000000 : ℝ),(-29269439/100000000 : ℝ)] ![(92715463881/2000000000000 : ℝ),(1976475364987/2500000000000 : ℝ),(1630519574219/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(12485483/100000000 : ℝ)|^31≤(92715463881/2000000000000 : ℝ)^21
          rw [show |(12485483/100000000 : ℝ)|=(12485483/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12485483 100000000 92715463881 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(42642269/50000000 : ℝ)|^31≤(1976475364987/2500000000000 : ℝ)^21
          rw [show |(42642269/50000000 : ℝ)|=(42642269/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 42642269 50000000 1976475364987 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29269439/100000000 : ℝ)|^31≤(1630519574219/10000000000000 : ℝ)^21
          rw [show |(-29269439/100000000 : ℝ)|=(29269439/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29269439 100000000 1630519574219 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u6 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hH2
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u7 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL3
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(2599210498949/10000000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u12 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 1 0) ≤ 0 := by
      have hh := hL5
      simp only [M2,U2,V2,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (3717543349/50000000000 : ℝ)*(X 0 0)+(10000000000001/10000000000000 : ℝ)*(X 0 1)+(-20020955763/250000000000 : ℝ)*(X 0 2)+(3717543349/50000000000 : ℝ)*(X 1 0)+(10000000000001/10000000000000 : ℝ)*(X 1 1)+(-20020955763/250000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_1 hpa X orders signs hx 2 hM2
        hL4 hcut0 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (211018277172952009677/62500000000000000000 : ℝ) := by
      linear_combination (8709771/25000000 : ℝ)*u0+(112511439/100000000 : ℝ)*u4+(224449/1562500 : ℝ)*u6+(6831837/100000000 : ℝ)*u7+(98146703/100000000 : ℝ)*u9+(1156071/25000000 : ℝ)*u12+(27331/25000 : ℝ)*u14+(1 : ℝ)*h34+(3187439/100000000 : ℝ)*h38+(1809633/4000000 : ℝ)*h55+(11177297/100000000 : ℝ)*h61+(115730517/100000000 : ℝ)*h68+(49089171/50000000 : ℝ)*h98+(15971697/100000000 : ℝ)*h107+(201365781/100000000 : ℝ)*h115+(101365781/100000000 : ℝ)*f.sum+(8039204453297/1000000000000000000000 : ℝ)*((hB.1 0 0).2)+(1085892539147/1000000000000000000000 : ℝ)*((hB.1 0 1).1)+(6838957361/8000000000000000000 : ℝ)*((hB.1 0 2).1)+(8182897311439/1000000000000000000000 : ℝ)*((hB.1 1 0).2)+(3500550653611/1000000000000000000000 : ℝ)*((hB.1 1 1).2)+(5895047727/8000000000000000000 : ℝ)*((hB.1 1 2).2)+(224449/15625000000000000000 : ℝ)*((hB.1 2 0).2)+(41028604101/15625000000000000000 : ℝ)*((hB.1 2 1).2)+(26251747057/4000000000000000000 : ℝ)*((hB.1 2 2).1)
    linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M2 ≤ U2 := (lt_of_not_ge hcut0).le
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u6 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hH2
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(2599210498949/10000000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (3717543349/50000000000 : ℝ)*(X 0 0)+(7121851197247/10000000000000 : ℝ)*(X 0 1)+(-1639283959007/2500000000000 : ℝ)*(X 0 2)+(3717543349/50000000000 : ℝ)*(X 1 0)+(7121851197247/10000000000000 : ℝ)*(X 1 1)+(-1639283959007/2500000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_3 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u15 : (14586281633/80000000000 : ℝ)*(X 0 0)+(2050406932893/2500000000000 : ℝ)*(X 0 1)+(-2198791383689/5000000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(2050406932893/2500000000000 : ℝ)*(X 1 1)+(-2198791383689/5000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_5 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (444929402007850026483/125000000000000000000 : ℝ) := by
      linear_combination (6544113/6250000 : ℝ)*u4+(3571/800000 : ℝ)*u6+(9524303/10000000 : ℝ)*u9+(21224991/100000000 : ℝ)*u14+(88099009/100000000 : ℝ)*u15+(14322943/50000000 : ℝ)*h0+(64322943/50000000 : ℝ)*h34+(288637/6250000 : ℝ)*h35+(30320023/50000000 : ℝ)*h55+(1408097/10000000 : ℝ)*h61+(10052207/50000000 : ℝ)*h141+(51920699/100000000 : ℝ)*h143+(209099593/100000000 : ℝ)*h151+(18997893/50000000 : ℝ)*h152+(55731101/100000000 : ℝ)*h153+(15167103/20000000 : ℝ)*f.sum+(18657985391/200000000000000000000 : ℝ)*((hB.1 0 0).1)+(27080502521/200000000000000000000 : ℝ)*((hB.1 0 1).2)+(12168549971/10000000000000000000 : ℝ)*((hB.1 0 2).1)+(2502401478117/1000000000000000000000 : ℝ)*((hB.1 1 0).1)+(1596783383867/1000000000000000000000 : ℝ)*((hB.1 1 1).2)+(85937512757/20000000000000000000 : ℝ)*((hB.1 1 2).1)+(2465435318611/500000000000000000000 : ℝ)*((hB.1 2 0).1)+(973822310161/500000000000000000000 : ℝ)*((hB.1 2 1).2)+(13714094173/4000000000000000000 : ℝ)*((hB.1 2 2).1)
    linarith only [result,f.failure]

theorem exclude300DoubleSmall186WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,2,0]]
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
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h115 : (-63714469/100000000 : ℝ)*(X 0 0)+(-30632203/50000000 : ℝ)*(X 0 1)+(-196431/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-63714469/100000000 : ℝ),(-30632203/50000000 : ℝ),(-196431/25000000 : ℝ)] ![(1028130152419/2000000000000 : ℝ),(1212882751853/2500000000000 : ℝ),(977074457/1250000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-63714469/100000000 : ℝ)|^31≤(1028130152419/2000000000000 : ℝ)^21
          rw [show |(-63714469/100000000 : ℝ)|=(63714469/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 63714469 100000000 1028130152419 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-30632203/50000000 : ℝ)|^31≤(1212882751853/2500000000000 : ℝ)^21
          rw [show |(-30632203/50000000 : ℝ)|=(30632203/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30632203 50000000 1212882751853 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-196431/25000000 : ℝ)|^31≤(977074457/1250000000000 : ℝ)^21
          rw [show |(-196431/25000000 : ℝ)|=(196431/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 196431 25000000 977074457 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h121 : (-5468593/10000000 : ℝ)*(X 0 0)+(-51826639/100000000 : ℝ)*(X 0 1)+(-34826937/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-5468593/10000000 : ℝ),(-51826639/100000000 : ℝ),(-34826937/100000000 : ℝ)] ![(4102555456951/10000000000000 : ℝ),(3789884059231/10000000000000 : ℝ),(1053779398529/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-5468593/10000000 : ℝ)|^31≤(4102555456951/10000000000000 : ℝ)^21
          rw [show |(-5468593/10000000 : ℝ)|=(5468593/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5468593 10000000 4102555456951 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-51826639/100000000 : ℝ)|^31≤(3789884059231/10000000000000 : ℝ)^21
          rw [show |(-51826639/100000000 : ℝ)|=(51826639/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51826639 100000000 3789884059231 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-34826937/100000000 : ℝ)|^31≤(1053779398529/5000000000000 : ℝ)^21
          rw [show |(-34826937/100000000 : ℝ)|=(34826937/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 34826937 100000000 1053779398529 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h122 : (12462229/12500000 : ℝ)*(X 1 0)+(-37477/1562500 : ℝ)*(X 1 1)+(497007/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(12462229/12500000 : ℝ),(-37477/1562500 : ℝ),(497007/100000000 : ℝ)] ![(9955426356073/10000000000000 : ℝ),(8119325039/2000000000000 : ℝ),(397550469/1000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(12462229/12500000 : ℝ)|^31≤(9955426356073/10000000000000 : ℝ)^21
          rw [show |(12462229/12500000 : ℝ)|=(12462229/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12462229 12500000 9955426356073 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-37477/1562500 : ℝ)|^31≤(8119325039/2000000000000 : ℝ)^21
          rw [show |(-37477/1562500 : ℝ)|=(37477/1562500 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 37477 1562500 8119325039 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(497007/100000000 : ℝ)|^31≤(397550469/1000000000000 : ℝ)^21
          rw [show |(497007/100000000 : ℝ)|=(497007/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 497007 100000000 397550469 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h126 : (1941973/50000000 : ℝ)*(X 2 0)+(16973507/25000000 : ℝ)*(X 2 1)+(56198513/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(1941973/50000000 : ℝ),(16973507/25000000 : ℝ),(56198513/100000000 : ℝ)] ![(82698666827/10000000000000 : ℝ),(5646136493257/10000000000000 : ℝ),(1067790808147/2500000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(1941973/50000000 : ℝ)|^31≤(82698666827/10000000000000 : ℝ)^21
          rw [show |(1941973/50000000 : ℝ)|=(1941973/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1941973 50000000 82698666827 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(16973507/25000000 : ℝ)|^31≤(5646136493257/10000000000000 : ℝ)^21
          rw [show |(16973507/25000000 : ℝ)|=(16973507/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 16973507 25000000 5646136493257 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(56198513/100000000 : ℝ)|^31≤(1067790808147/2500000000000 : ℝ)^21
          rw [show |(56198513/100000000 : ℝ)|=(56198513/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 56198513 100000000 1067790808147 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h127 : (-3475579/6250000 : ℝ)*(X 0 0)+(-53532089/100000000 : ℝ)*(X 0 1)+(-3940621/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-3475579/6250000 : ℝ),(-53532089/100000000 : ℝ),(-3940621/12500000 : ℝ)] ![(4205219269209/10000000000000 : ℝ),(3975418494923/10000000000000 : ℝ),(363872111739/2000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-3475579/6250000 : ℝ)|^31≤(4205219269209/10000000000000 : ℝ)^21
          rw [show |(-3475579/6250000 : ℝ)|=(3475579/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3475579 6250000 4205219269209 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-53532089/100000000 : ℝ)|^31≤(3975418494923/10000000000000 : ℝ)^21
          rw [show |(-53532089/100000000 : ℝ)|=(53532089/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 53532089 100000000 3975418494923 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3940621/12500000 : ℝ)|^31≤(363872111739/2000000000000 : ℝ)^21
          rw [show |(-3940621/12500000 : ℝ)|=(3940621/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3940621 12500000 363872111739 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h128 : (99810927/100000000 : ℝ)*(X 1 0)+(-1326359/100000000 : ℝ)*(X 1 1)+(-988221/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(99810927/100000000 : ℝ),(-1326359/100000000 : ℝ),(-988221/100000000 : ℝ)] ![(9972101792661/10000000000000 : ℝ),(16931295071/10000000000000 : ℝ),(10965354773/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(99810927/100000000 : ℝ)|^31≤(9972101792661/10000000000000 : ℝ)^21
          rw [show |(99810927/100000000 : ℝ)|=(99810927/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 99810927 100000000 9972101792661 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1326359/100000000 : ℝ)|^31≤(16931295071/10000000000000 : ℝ)^21
          rw [show |(-1326359/100000000 : ℝ)|=(1326359/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1326359 100000000 16931295071 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-988221/100000000 : ℝ)|^31≤(10965354773/10000000000000 : ℝ)^21
          rw [show |(-988221/100000000 : ℝ)|=(988221/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 988221 100000000 10965354773 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h132 : (1186933/5000000 : ℝ)*(X 2 0)+(73838757/100000000 : ℝ)*(X 2 1)+(38162311/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(1186933/5000000 : ℝ),(73838757/100000000 : ℝ),(38162311/100000000 : ℝ)] ![(74805651247/625000000000 : ℝ),(6390909269847/10000000000000 : ℝ),(2412198699891/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(1186933/5000000 : ℝ)|^31≤(74805651247/625000000000 : ℝ)^21
          rw [show |(1186933/5000000 : ℝ)|=(1186933/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1186933 5000000 74805651247 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(73838757/100000000 : ℝ)|^31≤(6390909269847/10000000000000 : ℝ)^21
          rw [show |(73838757/100000000 : ℝ)|=(73838757/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 73838757 100000000 6390909269847 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(38162311/100000000 : ℝ)|^31≤(2412198699891/10000000000000 : ℝ)^21
          rw [show |(38162311/100000000 : ℝ)|=(38162311/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 38162311 100000000 2412198699891 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  · have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u6 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hH2
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(2599210498949/10000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(2599210498949/10000000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (3717543349/50000000000 : ℝ)*(X 0 0)+(10000000000001/10000000000000 : ℝ)*(X 0 1)+(20020955763/250000000000 : ℝ)*(X 0 2)+(3717543349/50000000000 : ℝ)*(X 1 0)+(10000000000001/10000000000000 : ℝ)*(X 1 1)+(20020955763/250000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_1 hpa X orders signs hx 2 hM2
        hL4 hcut0 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (837639196848552047757/250000000000000000000 : ℝ) := by
      linear_combination (52967/78125 : ℝ)*u2+(125879/100000 : ℝ)*u4+(3311/20000 : ℝ)*u6+(27331/25000 : ℝ)*u9+(53676699/50000000 : ℝ)*u14+(49014699/50000000 : ℝ)*h34+(3311/20000 : ℝ)*h38+(35779459/50000000 : ℝ)*h55+(985301/50000000 : ℝ)*h88+(5776057/6250000 : ℝ)*h98+(742709/100000000 : ℝ)*h103+(497777/5000000 : ℝ)*h107+(44937301/50000000 : ℝ)*h115+(128240223/100000000 : ℝ)*h122+(119840019/100000000 : ℝ)*h127+(111685223/100000000 : ℝ)*f.sum+(6025909761/2500000000000000000 : ℝ)*((hB.1 0 0).1)+(849298764699/500000000000000000000 : ℝ)*((hB.1 0 1).1)+(32965414913/12500000000000000000 : ℝ)*((hB.1 0 2).2)+(14875088507/5000000000000000000 : ℝ)*((hB.1 1 0).1)+(2521865891199/500000000000000000000 : ℝ)*((hB.1 1 1).1)+(101604136701/25000000000000000000 : ℝ)*((hB.1 1 2).2)+(3311/200000000000000000 : ℝ)*((hB.1 2 0).2)+(2037979861/200000000000000000 : ℝ)*((hB.1 2 1).1)+(5513137/1600000000000000 : ℝ)*((hB.1 2 2).1)
    linarith only [result,f.failure]
  · have hcut0Lower : (1/2 : ℝ)*M2 ≤ U2 := (lt_of_not_ge hcut0).le
    have u2 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ 0 := by
      have hh := hL1
      simp only [M0,U0,V0,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u4 : (-10000000000001/10000000000000 : ℝ)*(X 1 0)+(-2599210498949/10000000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-10000000000001/10000000000000 : ℝ)*(X 2 0)+(-2599210498949/10000000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 0 hM0
        hL0 hH0 hL1 hH1
      change P 0 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u6 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 1) ≤ 0 := by
      have hh := hH2
      simp only [M1,U1,V1,orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u9 : (10000000000001/10000000000000 : ℝ)*(X 0 0)+(2599210498949/10000000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(10000000000001/10000000000000 : ℝ)*(X 2 0)+(2599210498949/10000000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ 0 := by
      have hh := chart_rectangle_2 hpa X orders signs hx 1 hM1
        hL2 hH2 hL3 hH3
      change P 1 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u14 : (3717543349/50000000000 : ℝ)*(X 0 0)+(7121851197247/10000000000000 : ℝ)*(X 0 1)+(1639283959007/2500000000000 : ℝ)*(X 0 2)+(3717543349/50000000000 : ℝ)*(X 1 0)+(7121851197247/10000000000000 : ℝ)*(X 1 1)+(1639283959007/2500000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_3 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have u15 : (14586281633/80000000000 : ℝ)*(X 0 0)+(2050406932893/2500000000000 : ℝ)*(X 0 1)+(2198791383689/5000000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(2050406932893/2500000000000 : ℝ)*(X 1 1)+(2198791383689/5000000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ 0 := by
      have hh := chart_rectangle_5 hpa X orders signs hx 2 hM2
        hcut0Lower hH4 hL5 hH5
      change P 2 ≤ _ at hh
      simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Bool.false_eq_true,if_true,if_false,pair0,pair1,pair2,Pi.add_apply] at hh
      linarith only [hh]
    have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (554254081374809241/156250000000000000 : ℝ) := by
      linear_combination (3645971/4000000 : ℝ)*u2+(27331/25000 : ℝ)*u4+(700217/50000000 : ℝ)*u6+(9863441/10000000 : ℝ)*u9+(36322861/100000000 : ℝ)*u14+(73001139/100000000 : ℝ)*u15+(1470177/5000000 : ℝ)*h0+(6470177/5000000 : ℝ)*h34+(56085797/100000000 : ℝ)*h55+(1068959/10000000 : ℝ)*h61+(6702339/100000000 : ℝ)*h98+(13262743/6250000 : ℝ)*h121+(4419853/10000000 : ℝ)*h126+(46744969/50000000 : ℝ)*h128+(797487/2500000 : ℝ)*h132+(20700087/25000000 : ℝ)*f.sum+(439785486117/200000000000000000000 : ℝ)*((hB.1 0 0).1)+(282285131853/200000000000000000000 : ℝ)*((hB.1 0 1).1)+(9130232209/10000000000000000000 : ℝ)*((hB.1 0 2).1)+(144657757113/40000000000000000000 : ℝ)*((hB.1 1 0).2)+(139825842073/40000000000000000000 : ℝ)*((hB.1 1 1).2)+(14754771593/20000000000000000000 : ℝ)*((hB.1 1 2).1)+(136960731041/100000000000000000000 : ℝ)*((hB.1 2 0).1)+(399505975909/100000000000000000000 : ℝ)*((hB.1 2 1).1)+(2114603553/800000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 2).2)
    linarith only [result,f.failure]

end HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup100_144_160_186Cell0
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

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 4) :
    Lower300Adverse p ((![100,144,160,186] : Fin 4 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (100 : Fin 409)).1 (representativePattern (100 : Fin 409)).2 at fixed
    have pattern : representativePattern (100 : Fin 409) = (![![0,1,2],![0,1,2],![2,0,1]], ![![true,true,true],![true,false,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup100_144_160_186Cell0.exclude300DoubleSmall100WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (144 : Fin 409)).1 (representativePattern (144 : Fin 409)).2 at fixed
    have pattern : representativePattern (144 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup100_144_160_186Cell0.exclude300DoubleSmall144WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (160 : Fin 409)).1 (representativePattern (160 : Fin 409)).2 at fixed
    have pattern : representativePattern (160 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![false,false,true],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup100_144_160_186Cell0.exclude300DoubleSmall160WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (186 : Fin 409)).1 (representativePattern (186 : Fin 409)).2 at fixed
    have pattern : representativePattern (186 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup100_144_160_186Cell0.exclude300DoubleSmall186WideDirectCell0 p ha hb _ fixed

#print axioms solution
