-- Prove2me | solution 1 for Hlawka290.bridge_double_small_272_273_274_279_280_281_282_287_288_289_290_292
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:57:40.787083+00:00
-- url     : https://prove2.me/submissions/6e7091fc-90e2-4c08-923f-7fbd52d12d75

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

namespace HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0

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

theorem exclude300DoubleSmall272WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h47 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(-51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h87 : (1 : ℝ)*(N 2)+(1 : ℝ)*(P 2) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 2]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-5028383/10000000 : ℝ)*(X 0 0)+(-5028383/10000000 : ℝ)*(X 0 1)+(5214397/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-5028383/10000000 : ℝ),(-5028383/10000000 : ℝ),(5214397/12500000 : ℝ)] ![(3624527281551/10000000000000 : ℝ),(3624527281551/10000000000000 : ℝ),(687735980701/2500000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-5028383/10000000 : ℝ)|^31≤(3624527281551/10000000000000 : ℝ)^21
          rw [show |(-5028383/10000000 : ℝ)|=(5028383/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5028383 10000000 3624527281551 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5028383/10000000 : ℝ)|^31≤(3624527281551/10000000000000 : ℝ)^21
          rw [show |(-5028383/10000000 : ℝ)|=(5028383/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5028383 10000000 3624527281551 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(5214397/12500000 : ℝ)|^31≤(687735980701/2500000000000 : ℝ)^21
          rw [show |(5214397/12500000 : ℝ)|=(5214397/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5214397 12500000 687735980701 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (7948051/12500000 : ℝ)*(X 1 0)+(-52749259/100000000 : ℝ)*(X 1 1)+(-5200601/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(7948051/12500000 : ℝ),(-52749259/100000000 : ℝ),(-5200601/25000000 : ℝ)] ![(2562583823981/5000000000000 : ℝ),(1944950018569/5000000000000 : ℝ),(246232679229/2500000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(7948051/12500000 : ℝ)|^31≤(2562583823981/5000000000000 : ℝ)^21
          rw [show |(7948051/12500000 : ℝ)|=(7948051/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7948051 12500000 2562583823981 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-52749259/100000000 : ℝ)|^31≤(1944950018569/5000000000000 : ℝ)^21
          rw [show |(-52749259/100000000 : ℝ)|=(52749259/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 52749259 100000000 1944950018569 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5200601/25000000 : ℝ)|^31≤(246232679229/2500000000000 : ℝ)^21
          rw [show |(-5200601/25000000 : ℝ)|=(5200601/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5200601 25000000 246232679229 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (33013502874662829/10000000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(13380537/25000000 : ℝ)*h43+(1183407/50000000 : ℝ)*h47+(54950129/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(65811407/100000000 : ℝ)*h68+(533921/4000000 : ℝ)*h80+(6601637/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(5556241/100000000 : ℝ)*h87+(110045009/100000000 : ℝ)*h98+(103767759/100000000 : ℝ)*h111+(74299903/50000000 : ℝ)*h113+(38677361/100000000 : ℝ)*h114+(1632637/1562500 : ℝ)*f.sum+(10849686447/8000000000000000000 : ℝ)*((hB.1 0 0).1)+(101081/2000000000000000 : ℝ)*((hB.1 0 1).1)+(22938751061/20000000000000000000 : ℝ)*((hB.1 0 2).2)+(1050899153/8000000000000000000 : ℝ)*((hB.1 1 0).2)+(18697597/10000000000000000 : ℝ)*((hB.1 1 1).2)+(15626814939/20000000000000000000 : ℝ)*((hB.1 1 2).1)+(2429713/10000000000000000 : ℝ)*((hB.1 2 1).2)+(2429713/10000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall273WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h1 : (-1 : ℝ)*(T) ≤ (-1 : ℝ) := by
    linarith only [f.Tone]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h47 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(-51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (3343503/6250000 : ℝ)*(X 1 0)+(-22190007/50000000 : ℝ)*(X 1 1)+(-22190007/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(3343503/6250000 : ℝ),(-22190007/50000000 : ℝ),(-22190007/50000000 : ℝ)] ![(3971468120479/10000000000000 : ℝ),(75356628597/250000000000 : ℝ),(75356628597/250000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(3343503/6250000 : ℝ)|^31≤(3971468120479/10000000000000 : ℝ)^21
          rw [show |(3343503/6250000 : ℝ)|=(3343503/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3343503 6250000 3971468120479 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-22190007/50000000 : ℝ)|^31≤(75356628597/250000000000 : ℝ)^21
          rw [show |(-22190007/50000000 : ℝ)|=(22190007/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 22190007 50000000 75356628597 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-22190007/50000000 : ℝ)|^31≤(75356628597/250000000000 : ℝ)^21
          rw [show |(-22190007/50000000 : ℝ)|=(22190007/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 22190007 50000000 75356628597 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-19224159/100000000 : ℝ)*(X 2 0)+(29380179/50000000 : ℝ)*(X 2 1)+(29380179/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-19224159/100000000 : ℝ),(29380179/50000000 : ℝ),(29380179/50000000 : ℝ)] ![(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 2)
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
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (14044770016474801223/4000000000000000000 : ℝ) := by
    linear_combination (12027113/20000000 : ℝ)*h1+(3702477/100000000 : ℝ)*h35+(89391117/100000000 : ℝ)*h43+(2384691/5000000 : ℝ)*h47+(1454259/4000000 : ℝ)*h55+(105621523/100000000 : ℝ)*h59+(7972887/20000000 : ℝ)*h60+(70691119/100000000 : ℝ)*h68+(41697297/100000000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(57061481/50000000 : ℝ)*h98+(27331/25000 : ℝ)*h111+(801217/781250 : ℝ)*h114+(9629749/50000000 : ℝ)*h115+(6669123/5000000 : ℝ)*f.sum+(3311523/2000000000000000 : ℝ)*((hB.1 0 0).2)+(3311523/2000000000000000 : ℝ)*((hB.1 0 1).2)+(984367/10000000000000000 : ℝ)*((hB.1 1 0).2)+(20744493983/20000000000000000000 : ℝ)*((hB.1 1 1).1)+(7984600141/8000000000000000000 : ℝ)*((hB.1 1 2).1)+(24093909/5000000000000000 : ℝ)*((hB.1 2 0).1)+(68288440017/20000000000000000000 : ℝ)*((hB.1 2 1).2)+(8222161741/8000000000000000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall274WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h47 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(-51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (3343503/6250000 : ℝ)*(X 1 0)+(-22190007/50000000 : ℝ)*(X 1 1)+(-22190007/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(3343503/6250000 : ℝ),(-22190007/50000000 : ℝ),(-22190007/50000000 : ℝ)] ![(3971468120479/10000000000000 : ℝ),(75356628597/250000000000 : ℝ),(75356628597/250000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(3343503/6250000 : ℝ)|^31≤(3971468120479/10000000000000 : ℝ)^21
          rw [show |(3343503/6250000 : ℝ)|=(3343503/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3343503 6250000 3971468120479 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-22190007/50000000 : ℝ)|^31≤(75356628597/250000000000 : ℝ)^21
          rw [show |(-22190007/50000000 : ℝ)|=(22190007/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 22190007 50000000 75356628597 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-22190007/50000000 : ℝ)|^31≤(75356628597/250000000000 : ℝ)^21
          rw [show |(-22190007/50000000 : ℝ)|=(22190007/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 22190007 50000000 75356628597 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-19224159/100000000 : ℝ)*(X 2 0)+(29380179/50000000 : ℝ)*(X 2 1)+(29380179/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-19224159/100000000 : ℝ),(29380179/50000000 : ℝ),(29380179/50000000 : ℝ)] ![(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 2)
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
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (14044770213850596423/4000000000000000000 : ℝ) := by
    linear_combination (79956143/100000000 : ℝ)*h34+(3702477/100000000 : ℝ)*h35+(129256883/100000000 : ℝ)*h43+(529211/781250 : ℝ)*h47+(1454259/4000000 : ℝ)*h55+(105621523/100000000 : ℝ)*h59+(20043857/100000000 : ℝ)*h60+(30825353/100000000 : ℝ)*h68+(21652109/100000000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(47038887/50000000 : ℝ)*h98+(27331/25000 : ℝ)*h111+(801217/781250 : ℝ)*h114+(9629749/50000000 : ℝ)*h115+(14167159/12500000 : ℝ)*f.sum+(3311523/2000000000000000 : ℝ)*((hB.1 0 0).1)+(3311523/2000000000000000 : ℝ)*((hB.1 0 1).2)+(32130863/10000000000000000 : ℝ)*((hB.1 1 0).1)+(20744493983/20000000000000000000 : ℝ)*((hB.1 1 1).1)+(7984600141/8000000000000000000 : ℝ)*((hB.1 1 2).1)+(24093909/5000000000000000 : ℝ)*((hB.1 2 0).1)+(68288440017/20000000000000000000 : ℝ)*((hB.1 2 1).2)+(8222161741/8000000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall279WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-26961539/50000000 : ℝ)*(X 0 0)+(-26961539/50000000 : ℝ)*(X 0 1)+(-8298387/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(-8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(-8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (26961539/50000000 : ℝ)*(X 1 0)+(-26961539/50000000 : ℝ)*(X 1 1)+(8298387/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16052653935325281/5000000000000000 : ℝ) := by
    linear_combination (8163877/50000000 : ℝ)*h43+(32606261/100000000 : ℝ)*h54+(9090443/50000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(1 : ℝ)*h60+(5668121/6250000 : ℝ)*h68+(46430961/100000000 : ℝ)*h80+(5942649/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(10701769/10000000 : ℝ)*h98+(1959729/12500000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(5668121/6250000 : ℝ)*h113+(58163877/50000000 : ℝ)*h114+(10701769/10000000 : ℝ)*f.sum+(10692447/5000000000000000 : ℝ)*((hB.1 0 0).1)+(9300623/10000000000000000 : ℝ)*((hB.1 0 1).2)+(14883689/2000000000000000 : ℝ)*((hB.1 0 2).2)+(33317357/5000000000000000 : ℝ)*((hB.1 1 0).1)+(3837891/1000000000000000 : ℝ)*((hB.1 1 1).2)+(23492019/5000000000000000 : ℝ)*((hB.1 1 2).2)+(2429713/10000000000000000 : ℝ)*((hB.1 2 1).2)+(30685517/10000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall280WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-26961539/50000000 : ℝ)*(X 0 0)+(-26961539/50000000 : ℝ)*(X 0 1)+(-8298387/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(-8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(-8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (26961539/50000000 : ℝ)*(X 1 0)+(-26961539/50000000 : ℝ)*(X 1 1)+(8298387/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16052654340485367/5000000000000000 : ℝ) := by
    linear_combination (1398057/25000000 : ℝ)*h43+(19197593/50000000 : ℝ)*h54+(23969811/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(1 : ℝ)*h60+(101425461/100000000 : ℝ)*h68+(8128407/20000000 : ℝ)*h80+(5942649/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(10701769/10000000 : ℝ)*h98+(1289027/6250000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(101425461/100000000 : ℝ)*h113+(26398057/25000000 : ℝ)*h114+(10701769/10000000 : ℝ)*f.sum+(2169967/312500000000000 : ℝ)*((hB.1 0 0).1)+(38753427/10000000000000000 : ℝ)*((hB.1 0 1).1)+(1139183/2000000000000000 : ℝ)*((hB.1 0 2).2)+(19617157/5000000000000000 : ℝ)*((hB.1 1 0).2)+(33745059/5000000000000000 : ℝ)*((hB.1 1 1).1)+(715941/625000000000000 : ℝ)*((hB.1 1 2).2)+(97570287/10000000000000000 : ℝ)*((hB.1 2 1).1)+(30685517/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).1)+(1/100000000 : ℝ)*((hB.2.1 1).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall281WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-26961539/50000000 : ℝ)*(X 0 0)+(-26961539/50000000 : ℝ)*(X 0 1)+(-8298387/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(-8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(-8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (26961539/50000000 : ℝ)*(X 1 0)+(-26961539/50000000 : ℝ)*(X 1 1)+(8298387/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (3210530862607191/1000000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(101425461/100000000 : ℝ)*h43+(8128407/20000000 : ℝ)*h54+(26216661/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(1398057/25000000 : ℝ)*h68+(19197593/50000000 : ℝ)*h80+(5942649/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(10701769/10000000 : ℝ)*h98+(1289027/6250000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(26398057/25000000 : ℝ)*h113+(101425461/100000000 : ℝ)*h114+(10701769/10000000 : ℝ)*f.sum+(19617157/5000000000000000 : ℝ)*((hB.1 0 0).1)+(36804601/10000000000000000 : ℝ)*((hB.1 0 1).1)+(19230461/10000000000000000 : ℝ)*((hB.1 0 2).2)+(2169967/312500000000000 : ℝ)*((hB.1 1 0).2)+(955033/312500000000000 : ℝ)*((hB.1 1 1).2)+(37505199/5000000000000000 : ℝ)*((hB.1 1 2).1)+(2429713/10000000000000000 : ℝ)*((hB.1 2 1).2)+(69314483/10000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).1)+(1/100000000 : ℝ)*((hB.2.1 1).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall282WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h57 : (1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := signed_main_le_norm hp₁ X orders signs 0
    change _ ≤ P 0 at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-26961539/50000000 : ℝ)*(X 0 0)+(-26961539/50000000 : ℝ)*(X 0 1)+(-8298387/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(-8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(-8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (26961539/50000000 : ℝ)*(X 1 0)+(-26961539/50000000 : ℝ)*(X 1 1)+(8298387/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26961539/50000000 : ℝ)|^31≤(502294406337/1250000000000 : ℝ)^21
          rw [show |(-26961539/50000000 : ℝ)|=(26961539/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26961539 50000000 502294406337 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (64210615431445362921/20000000000000000000 : ℝ) := by
    linear_combination (19517069/20000000 : ℝ)*h34+(10701769/10000000 : ℝ)*h43+(275153/50000000 : ℝ)*h55+(82135699/100000000 : ℝ)*h57+(191459699/100000000 : ℝ)*h59+(482931/20000000 : ℝ)*h60+(5339093/12500000 : ℝ)*h80+(5942649/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(10701769/10000000 : ℝ)*h98+(21899103/100000000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(19517069/20000000 : ℝ)*h113+(13679043/12500000 : ℝ)*h114+(10701769/10000000 : ℝ)*f.sum+(3945047/2500000000000000 : ℝ)*((hB.1 0 0).1)+(534019/400000000000000 : ℝ)*((hB.1 0 1).1)+(30924347/10000000000000000 : ℝ)*((hB.1 0 2).2)+(710693/1000000000000000 : ℝ)*((hB.1 1 0).1)+(37801800321/20000000000000000000 : ℝ)*((hB.1 1 1).2)+(12915893133/8000000000000000000 : ℝ)*((hB.1 1 2).1)+(28447366321/20000000000000000000 : ℝ)*((hB.1 2 1).2)+(17714269933/8000000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 1).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall287WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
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
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-5700857/10000000 : ℝ)*(X 0 0)+(-5700857/10000000 : ℝ)*(X 0 1)+(-3097641/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-5700857/10000000 : ℝ),(-5700857/10000000 : ℝ),(-3097641/12500000 : ℝ)] ![(2181178329339/5000000000000 : ℝ),(2181178329339/5000000000000 : ℝ),(51011405129/400000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-5700857/10000000 : ℝ)|^31≤(2181178329339/5000000000000 : ℝ)^21
          rw [show |(-5700857/10000000 : ℝ)|=(5700857/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5700857 10000000 2181178329339 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5700857/10000000 : ℝ)|^31≤(2181178329339/5000000000000 : ℝ)^21
          rw [show |(-5700857/10000000 : ℝ)|=(5700857/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5700857 10000000 2181178329339 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3097641/12500000 : ℝ)|^31≤(51011405129/400000000000 : ℝ)^21
          rw [show |(-3097641/12500000 : ℝ)|=(3097641/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3097641 12500000 51011405129 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (5028383/10000000 : ℝ)*(X 1 0)+(-5214397/12500000 : ℝ)*(X 1 1)+(5028383/10000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(5028383/10000000 : ℝ),(-5214397/12500000 : ℝ),(5028383/10000000 : ℝ)] ![(3624527281551/10000000000000 : ℝ),(687735980701/2500000000000 : ℝ),(3624527281551/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(5028383/10000000 : ℝ)|^31≤(3624527281551/10000000000000 : ℝ)^21
          rw [show |(5028383/10000000 : ℝ)|=(5028383/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5028383 10000000 3624527281551 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5214397/12500000 : ℝ)|^31≤(687735980701/2500000000000 : ℝ)^21
          rw [show |(-5214397/12500000 : ℝ)|=(5214397/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5214397 12500000 687735980701 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(5028383/10000000 : ℝ)|^31≤(3624527281551/10000000000000 : ℝ)^21
          rw [show |(5028383/10000000 : ℝ)|=(5028383/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5028383 10000000 3624527281551 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (8458406027100087/2500000000000000 : ℝ) := by
    linear_combination (702731/20000000 : ℝ)*h34+(7173527/10000000 : ℝ)*h43+(4461621/50000000 : ℝ)*h54+(110129/25000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(54005141/100000000 : ℝ)*h60+(75721889/100000000 : ℝ)*h68+(21508531/100000000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(10620301/25000000 : ℝ)*h88+(3514877/5000000 : ℝ)*h98+(16710699/25000000 : ℝ)*h111+(5569641/12500000 : ℝ)*h113+(18212399/20000000 : ℝ)*h114+(112778743/100000000 : ℝ)*f.sum+(7984316533/2000000000000000000 : ℝ)*((hB.1 0 0).1)+(1314217/400000000000000 : ℝ)*((hB.1 0 1).1)+(11083991679/5000000000000000000 : ℝ)*((hB.1 0 2).1)+(6690121467/2000000000000000000 : ℝ)*((hB.1 1 0).2)+(17104109/5000000000000000 : ℝ)*((hB.1 1 1).2)+(5970247821/5000000000000000000 : ℝ)*((hB.1 1 2).2)+(97570287/10000000000000000 : ℝ)*((hB.1 2 1).1)+(30685517/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall288WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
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
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-5700857/10000000 : ℝ)*(X 0 0)+(-5700857/10000000 : ℝ)*(X 0 1)+(-3097641/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-5700857/10000000 : ℝ),(-5700857/10000000 : ℝ),(-3097641/12500000 : ℝ)] ![(2181178329339/5000000000000 : ℝ),(2181178329339/5000000000000 : ℝ),(51011405129/400000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-5700857/10000000 : ℝ)|^31≤(2181178329339/5000000000000 : ℝ)^21
          rw [show |(-5700857/10000000 : ℝ)|=(5700857/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5700857 10000000 2181178329339 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5700857/10000000 : ℝ)|^31≤(2181178329339/5000000000000 : ℝ)^21
          rw [show |(-5700857/10000000 : ℝ)|=(5700857/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5700857 10000000 2181178329339 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3097641/12500000 : ℝ)|^31≤(51011405129/400000000000 : ℝ)^21
          rw [show |(-3097641/12500000 : ℝ)|=(3097641/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3097641 12500000 51011405129 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (5028383/10000000 : ℝ)*(X 1 0)+(-5214397/12500000 : ℝ)*(X 1 1)+(5028383/10000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(5028383/10000000 : ℝ),(-5214397/12500000 : ℝ),(5028383/10000000 : ℝ)] ![(3624527281551/10000000000000 : ℝ),(687735980701/2500000000000 : ℝ),(3624527281551/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(5028383/10000000 : ℝ)|^31≤(3624527281551/10000000000000 : ℝ)^21
          rw [show |(5028383/10000000 : ℝ)|=(5028383/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5028383 10000000 3624527281551 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5214397/12500000 : ℝ)|^31≤(687735980701/2500000000000 : ℝ)^21
          rw [show |(-5214397/12500000 : ℝ)|=(5214397/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5214397 12500000 687735980701 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(5028383/10000000 : ℝ)|^31≤(3624527281551/10000000000000 : ℝ)^21
          rw [show |(5028383/10000000 : ℝ)|=(5028383/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5028383 10000000 3624527281551 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (8458406177100087/2500000000000000 : ℝ) := by
    linear_combination (871511/3125000 : ℝ)*h34+(48054983/50000000 : ℝ)*h43+(4461621/50000000 : ℝ)*h54+(110129/25000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(5926089/20000000 : ℝ)*h60+(51347193/100000000 : ℝ)*h68+(21508531/100000000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(10620301/25000000 : ℝ)*h88+(3514877/5000000 : ℝ)*h98+(16710699/25000000 : ℝ)*h111+(5569641/12500000 : ℝ)*h113+(18212399/20000000 : ℝ)*h114+(112778743/100000000 : ℝ)*f.sum+(11780899467/2000000000000000000 : ℝ)*((hB.1 0 0).1)+(1314217/400000000000000 : ℝ)*((hB.1 0 1).1)+(11083991679/5000000000000000000 : ℝ)*((hB.1 0 2).1)+(2893538533/2000000000000000000 : ℝ)*((hB.1 1 0).2)+(17104109/5000000000000000 : ℝ)*((hB.1 1 1).2)+(5970247821/5000000000000000000 : ℝ)*((hB.1 1 2).2)+(97570287/10000000000000000 : ℝ)*((hB.1 2 1).1)+(30685517/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).1)+(1/100000000 : ℝ)*((hB.2.1 2).2)+(1/100000000 : ℝ)*(hB.2.2.2.2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall289WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-4751041/10000000 : ℝ)*(X 0 0)+(-4751041/10000000 : ℝ)*(X 0 1)+(-4751041/10000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-4751041/10000000 : ℝ),(-4751041/10000000 : ℝ),(-4751041/10000000 : ℝ)] ![(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (30732131/50000000 : ℝ)*(X 1 0)+(-25495199/50000000 : ℝ)*(X 1 1)+(26717979/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(30732131/50000000 : ℝ),(-25495199/50000000 : ℝ),(26717979/100000000 : ℝ)] ![(4874912227677/10000000000000 : ℝ),(924990288861/2500000000000 : ℝ),(712562468499/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(30732131/50000000 : ℝ)|^31≤(4874912227677/10000000000000 : ℝ)^21
          rw [show |(30732131/50000000 : ℝ)|=(30732131/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30732131 50000000 4874912227677 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-25495199/50000000 : ℝ)|^31≤(924990288861/2500000000000 : ℝ)^21
          rw [show |(-25495199/50000000 : ℝ)|=(25495199/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 25495199 50000000 924990288861 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(26717979/100000000 : ℝ)|^31≤(712562468499/5000000000000 : ℝ)^21
          rw [show |(26717979/100000000 : ℝ)|=(26717979/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26717979 100000000 712562468499 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (8427716255636727/2500000000000000 : ℝ) := by
    linear_combination (14647921/25000000 : ℝ)*h34+(1555877/10000000 : ℝ)*h43+(73946141/100000000 : ℝ)*h54+(24231143/50000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(10352079/25000000 : ℝ)*h60+(90146071/100000000 : ℝ)*h68+(32559899/100000000 : ℝ)*h80+(17001129/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(28092387/25000000 : ℝ)*h98+(27331/25000 : ℝ)*h111+(77701231/50000000 : ℝ)*h113+(31815897/50000000 : ℝ)*h114+(28092387/25000000 : ℝ)*f.sum+(237407/2000000000000000 : ℝ)*((hB.1 0 0).2)+(237407/2000000000000000 : ℝ)*((hB.1 0 1).2)+(1610653/1250000000000000 : ℝ)*((hB.1 0 2).2)+(41388413/10000000000000000 : ℝ)*((hB.1 1 0).1)+(1261389/1000000000000000 : ℝ)*((hB.1 1 1).1)+(5138809/10000000000000000 : ℝ)*((hB.1 1 2).1)+(2429713/10000000000000000 : ℝ)*((hB.1 2 1).2)+(30685517/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall290WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-4751041/10000000 : ℝ)*(X 0 0)+(-4751041/10000000 : ℝ)*(X 0 1)+(-4751041/10000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-4751041/10000000 : ℝ),(-4751041/10000000 : ℝ),(-4751041/10000000 : ℝ)] ![(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (30732131/50000000 : ℝ)*(X 1 0)+(-25495199/50000000 : ℝ)*(X 1 1)+(26717979/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(30732131/50000000 : ℝ),(-25495199/50000000 : ℝ),(26717979/100000000 : ℝ)] ![(4874912227677/10000000000000 : ℝ),(924990288861/2500000000000 : ℝ),(712562468499/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(30732131/50000000 : ℝ)|^31≤(4874912227677/10000000000000 : ℝ)^21
          rw [show |(30732131/50000000 : ℝ)|=(30732131/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30732131 50000000 4874912227677 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-25495199/50000000 : ℝ)|^31≤(924990288861/2500000000000 : ℝ)^21
          rw [show |(-25495199/50000000 : ℝ)|=(25495199/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 25495199 50000000 924990288861 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(26717979/100000000 : ℝ)|^31≤(712562468499/5000000000000 : ℝ)^21
          rw [show |(26717979/100000000 : ℝ)|=(26717979/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26717979 100000000 712562468499 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16855432607058039/5000000000000000 : ℝ) := by
    linear_combination (1969149/2000000 : ℝ)*h34+(6928067/12500000 : ℝ)*h43+(73946141/100000000 : ℝ)*h54+(24231143/50000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(30851/2000000 : ℝ)*h60+(10056061/20000000 : ℝ)*h68+(32559899/100000000 : ℝ)*h80+(17001129/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(28092387/25000000 : ℝ)*h98+(27331/25000 : ℝ)*h111+(77701231/50000000 : ℝ)*h113+(31815897/50000000 : ℝ)*h114+(28092387/25000000 : ℝ)*f.sum+(6385639/2000000000000000 : ℝ)*((hB.1 0 0).1)+(237407/2000000000000000 : ℝ)*((hB.1 0 1).2)+(1610653/1250000000000000 : ℝ)*((hB.1 0 2).2)+(74503643/10000000000000000 : ℝ)*((hB.1 1 0).1)+(1261389/1000000000000000 : ℝ)*((hB.1 1 1).1)+(5138809/10000000000000000 : ℝ)*((hB.1 1 2).1)+(2429713/10000000000000000 : ℝ)*((hB.1 2 1).2)+(30685517/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall292WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h106 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (-1208789/2000000 : ℝ)*(X 0 0)+(-1208789/2000000 : ℝ)*(X 0 1)+(6474363/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-1208789/2000000 : ℝ),(-1208789/2000000 : ℝ),(6474363/50000000 : ℝ)] ![(2377701952477/5000000000000 : ℝ),(2377701952477/5000000000000 : ℝ),(489190498397/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-1208789/2000000 : ℝ)|^31≤(2377701952477/5000000000000 : ℝ)^21
          rw [show |(-1208789/2000000 : ℝ)|=(1208789/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1208789 2000000 2377701952477 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1208789/2000000 : ℝ)|^31≤(2377701952477/5000000000000 : ℝ)^21
          rw [show |(-1208789/2000000 : ℝ)|=(1208789/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1208789 2000000 2377701952477 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6474363/50000000 : ℝ)|^31≤(489190498397/10000000000000 : ℝ)^21
          rw [show |(6474363/50000000 : ℝ)|=(6474363/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6474363 50000000 489190498397 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (7729389/12500000 : ℝ)*(X 1 0)+(6155743/100000000 : ℝ)*(X 1 1)+(7729389/12500000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(7729389/12500000 : ℝ),(6155743/100000000 : ℝ),(7729389/12500000 : ℝ)] ![(4918394036569/10000000000000 : ℝ),(163210229359/10000000000000 : ℝ),(4918394036569/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(7729389/12500000 : ℝ)|^31≤(4918394036569/10000000000000 : ℝ)^21
          rw [show |(7729389/12500000 : ℝ)|=(7729389/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7729389 12500000 4918394036569 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6155743/100000000 : ℝ)|^31≤(163210229359/10000000000000 : ℝ)^21
          rw [show |(6155743/100000000 : ℝ)|=(6155743/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6155743 100000000 163210229359 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(7729389/12500000 : ℝ)|^31≤(4918394036569/10000000000000 : ℝ)^21
          rw [show |(7729389/12500000 : ℝ)|=(7729389/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7729389 12500000 4918394036569 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (6654382942140633/2000000000000000 : ℝ) := by
    linear_combination (35078343/100000000 : ℝ)*h43+(10711391/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(1 : ℝ)*h60+(4798529/25000000 : ℝ)*h68+(1632619/5000000 : ℝ)*h80+(35544813/50000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(20622637/100000000 : ℝ)*h98+(90283743/100000000 : ℝ)*h103+(3696401/50000000 : ℝ)*h106+(27331/25000 : ℝ)*h111+(18957009/25000000 : ℝ)*h112+(191712263/100000000 : ℝ)*h113+(110906379/100000000 : ℝ)*f.sum+(11853851/5000000000000000 : ℝ)*((hB.1 0 0).1)+(47899/50000000000000 : ℝ)*((hB.1 0 1).1)+(26422883/5000000000000000 : ℝ)*((hB.1 0 2).2)+(15746821/5000000000000000 : ℝ)*((hB.1 1 0).2)+(24169037/5000000000000000 : ℝ)*((hB.1 1 1).2)+(37820841/10000000000000000 : ℝ)*((hB.1 1 2).1)+(2429713/10000000000000000 : ℝ)*((hB.1 2 1).2)+(30685517/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 2).2)
  linarith only [result,f.failure]

end HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0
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

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 12) :
    Lower300Adverse p ((![272,273,274,279,280,281,282,287,288,289,290,292] : Fin 12 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (272 : Fin 409)).1 (representativePattern (272 : Fin 409)).2 at fixed
    have pattern : representativePattern (272 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall272WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (273 : Fin 409)).1 (representativePattern (273 : Fin 409)).2 at fixed
    have pattern : representativePattern (273 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,true],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall273WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (274 : Fin 409)).1 (representativePattern (274 : Fin 409)).2 at fixed
    have pattern : representativePattern (274 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall274WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (279 : Fin 409)).1 (representativePattern (279 : Fin 409)).2 at fixed
    have pattern : representativePattern (279 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,true,false],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall279WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (280 : Fin 409)).1 (representativePattern (280 : Fin 409)).2 at fixed
    have pattern : representativePattern (280 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall280WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (281 : Fin 409)).1 (representativePattern (281 : Fin 409)).2 at fixed
    have pattern : representativePattern (281 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall281WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (282 : Fin 409)).1 (representativePattern (282 : Fin 409)).2 at fixed
    have pattern : representativePattern (282 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall282WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (287 : Fin 409)).1 (representativePattern (287 : Fin 409)).2 at fixed
    have pattern : representativePattern (287 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,false],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall287WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (288 : Fin 409)).1 (representativePattern (288 : Fin 409)).2 at fixed
    have pattern : representativePattern (288 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall288WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (289 : Fin 409)).1 (representativePattern (289 : Fin 409)).2 at fixed
    have pattern : representativePattern (289 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall289WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (290 : Fin 409)).1 (representativePattern (290 : Fin 409)).2 at fixed
    have pattern : representativePattern (290 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall290WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (292 : Fin 409)).1 (representativePattern (292 : Fin 409)).2 at fixed
    have pattern : representativePattern (292 : Fin 409) = (![![0,1,2],![0,2,1],![2,0,1]], ![![true,true,true],![false,true,false],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup272_273_274_279_280_281_282_287_288_289_290_292Cell0.exclude300DoubleSmall292WideDirectCell0 p ha hb _ fixed

#print axioms solution
