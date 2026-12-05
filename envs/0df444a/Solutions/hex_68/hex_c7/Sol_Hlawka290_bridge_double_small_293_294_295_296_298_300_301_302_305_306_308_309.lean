-- Prove2me | solution 1 for Hlawka290.bridge_double_small_293_294_295_296_298_300_301_302_305_306_308_309
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:57:43.895973+00:00
-- url     : https://prove2.me/submissions/85b434f8-dd91-44f8-bbed-b0689d294ba5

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

namespace HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0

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

theorem exclude300DoubleSmall293WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,true,true]]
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
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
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
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(-14586281633/80000000000 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (58304829/100000000 : ℝ)*(X 1 0)+(10372033/50000000 : ℝ)*(X 1 1)+(58304829/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(58304829/100000000 : ℝ),(10372033/50000000 : ℝ),(58304829/100000000 : ℝ)] ![(4509571245447/10000000000000 : ℝ),(61303500923/625000000000 : ℝ),(4509571245447/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(10372033/50000000 : ℝ)|^31≤(61303500923/625000000000 : ℝ)^21
          rw [show |(10372033/50000000 : ℝ)|=(10372033/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10372033 50000000 61303500923 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (7389859/100000000 : ℝ)*(X 2 0)+(61619749/100000000 : ℝ)*(X 2 1)+(-61619749/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(7389859/100000000 : ℝ),(61619749/100000000 : ℝ),(-61619749/100000000 : ℝ)] ![(213742784379/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(7389859/100000000 : ℝ)|^31≤(213742784379/10000000000000 : ℝ)^21
          rw [show |(7389859/100000000 : ℝ)|=(7389859/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7389859 100000000 213742784379 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(-61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (33503025323431052883/10000000000000000000 : ℝ) := by
    linear_combination (27181049/100000000 : ℝ)*h34+(138857797/100000000 : ℝ)*h43+(4297837/100000000 : ℝ)*h55+(3463429/100000000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(31113537/100000000 : ℝ)*h60+(47249/250000 : ℝ)*h80+(39202977/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(20852707/50000000 : ℝ)*h88+(1444001/6250000 : ℝ)*h103+(11958303/100000000 : ℝ)*h107+(33809293/50000000 : ℝ)*h111+(71395143/50000000 : ℝ)*h114+(23433659/50000000 : ℝ)*h115+(27919187/25000000 : ℝ)*f.sum+(13446465153/10000000000000000000 : ℝ)*((hB.1 0 0).2)+(3866338531/4000000000000000000 : ℝ)*((hB.1 0 1).1)+(7063951/5000000000000000 : ℝ)*((hB.1 0 2).2)+(5355371153/10000000000000000000 : ℝ)*((hB.1 1 0).2)+(22917695731/4000000000000000000 : ℝ)*((hB.1 1 1).1)+(8466521/10000000000000000 : ℝ)*((hB.1 1 2).2)+(14135919/5000000000000000 : ℝ)*((hB.1 2 0).2)+(69033469/10000000000000000 : ℝ)*((hB.1 2 1).1)+(2148699/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall294WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,0,1]]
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
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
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
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-78296659/100000000 : ℝ)*(X 0 0)+(-3482111/12500000 : ℝ)*(X 0 1)+(3482111/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-78296659/100000000 : ℝ),(-3482111/12500000 : ℝ),(3482111/12500000 : ℝ)] ![(3484293842253/5000000000000 : ℝ),(1515705364353/10000000000000 : ℝ),(1515705364353/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-78296659/100000000 : ℝ)|^31≤(3484293842253/5000000000000 : ℝ)^21
          rw [show |(-78296659/100000000 : ℝ)|=(78296659/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 78296659 100000000 3484293842253 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3482111/12500000 : ℝ)|^31≤(1515705364353/10000000000000 : ℝ)^21
          rw [show |(-3482111/12500000 : ℝ)|=(3482111/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3482111 12500000 1515705364353 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3482111/12500000 : ℝ)|^31≤(1515705364353/10000000000000 : ℝ)^21
          rw [show |(3482111/12500000 : ℝ)|=(3482111/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3482111 12500000 1515705364353 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (58304829/100000000 : ℝ)*(X 1 0)+(10372033/50000000 : ℝ)*(X 1 1)+(58304829/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(58304829/100000000 : ℝ),(10372033/50000000 : ℝ),(58304829/100000000 : ℝ)] ![(4509571245447/10000000000000 : ℝ),(61303500923/625000000000 : ℝ),(4509571245447/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(10372033/50000000 : ℝ)|^31≤(61303500923/625000000000 : ℝ)^21
          rw [show |(10372033/50000000 : ℝ)|=(10372033/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10372033 50000000 61303500923 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (7389859/100000000 : ℝ)*(X 2 0)+(61619749/100000000 : ℝ)*(X 2 1)+(-61619749/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(7389859/100000000 : ℝ),(61619749/100000000 : ℝ),(-61619749/100000000 : ℝ)] ![(213742784379/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(7389859/100000000 : ℝ)|^31≤(213742784379/10000000000000 : ℝ)^21
          rw [show |(7389859/100000000 : ℝ)|=(7389859/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7389859 100000000 213742784379 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(-61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (3347121227171643789/1000000000000000000 : ℝ) := by
    linear_combination (2733367/6250000 : ℝ)*h34+(56929039/100000000 : ℝ)*h43+(3165863/12500000 : ℝ)*h55+(467053/10000000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(41700883/100000000 : ℝ)*h60+(8878763/100000000 : ℝ)*h80+(1216837/3125000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(3641311/25000000 : ℝ)*h88+(3380357/10000000 : ℝ)*h103+(23689689/25000000 : ℝ)*h111+(49187767/50000000 : ℝ)*h113+(4789737/3125000 : ℝ)*h114+(31600943/50000000 : ℝ)*h115+(111570701/100000000 : ℝ)*f.sum+(2457246469/5000000000000000000 : ℝ)*((hB.1 0 0).2)+(14274979263/2000000000000000000 : ℝ)*((hB.1 0 1).2)+(8154971/1000000000000000 : ℝ)*((hB.1 0 2).2)+(15152774531/5000000000000000000 : ℝ)*((hB.1 1 0).1)+(10738128663/2000000000000000000 : ℝ)*((hB.1 1 1).2)+(20878479/10000000000000000 : ℝ)*((hB.1 1 2).2)+(13037037/5000000000000000 : ℝ)*((hB.1 2 0).1)+(150783099/10000000000000000 : ℝ)*((hB.1 2 1).2)+(17667869/10000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 2).1)+(1/100000000 : ℝ)*(hB.2.2.2.1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall295WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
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
  have h82 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h107 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(-14586281633/80000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (465089/6250000 : ℝ)*(X 0 0)+(4341697/12500000 : ℝ)*(X 0 1)+(-669293/800000 : ℝ)*(X 0 2)+(465089/6250000 : ℝ)*(X 1 0)+(4341697/12500000 : ℝ)*(X 1 1)+(-669293/800000 : ℝ)*(X 1 2)+(465089/6250000 : ℝ)*(X 2 0)+(4341697/12500000 : ℝ)*(X 2 1)+(-669293/800000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(465089/6250000 : ℝ),(4341697/12500000 : ℝ),(-669293/800000 : ℝ)] ![(53987027581/2500000000000 : ℝ),(419844800499/2000000000000 : ℝ),(7684826302901/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(465089/6250000 : ℝ)|^31≤(53987027581/2500000000000 : ℝ)^21
          rw [show |(465089/6250000 : ℝ)|=(465089/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 465089 6250000 53987027581 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4341697/12500000 : ℝ)|^31≤(419844800499/2000000000000 : ℝ)^21
          rw [show |(4341697/12500000 : ℝ)|=(4341697/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4341697 12500000 419844800499 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-669293/800000 : ℝ)|^31≤(7684826302901/10000000000000 : ℝ)^21
          rw [show |(-669293/800000 : ℝ)|=(669293/800000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 669293 800000 7684826302901 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (-57333871/100000000 : ℝ)*(X 0 0)+(-1487697/6250000 : ℝ)*(X 0 1)+(-57333871/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-57333871/100000000 : ℝ),(-1487697/6250000 : ℝ),(-57333871/100000000 : ℝ)] ![(4399152426693/10000000000000 : ℝ),(600846790411/5000000000000 : ℝ),(4399152426693/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-57333871/100000000 : ℝ)|^31≤(4399152426693/10000000000000 : ℝ)^21
          rw [show |(-57333871/100000000 : ℝ)|=(57333871/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 57333871 100000000 4399152426693 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1487697/6250000 : ℝ)|^31≤(600846790411/5000000000000 : ℝ)^21
          rw [show |(-1487697/6250000 : ℝ)|=(1487697/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1487697 6250000 600846790411 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-57333871/100000000 : ℝ)|^31≤(4399152426693/10000000000000 : ℝ)^21
          rw [show |(-57333871/100000000 : ℝ)|=(57333871/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 57333871 100000000 4399152426693 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-54835957/100000000 : ℝ)*(X 0 0)+(4715363/50000000 : ℝ)*(X 0 1)+(-6730893/10000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-54835957/100000000 : ℝ),(4715363/50000000 : ℝ),(-6730893/10000000 : ℝ)] ![(823836186941/2000000000000 : ℝ),(30636086199/1000000000000 : ℝ),(55744565859/100000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-54835957/100000000 : ℝ)|^31≤(823836186941/2000000000000 : ℝ)^21
          rw [show |(-54835957/100000000 : ℝ)|=(54835957/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 54835957 100000000 823836186941 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4715363/50000000 : ℝ)|^31≤(30636086199/1000000000000 : ℝ)^21
          rw [show |(4715363/50000000 : ℝ)|=(4715363/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4715363 50000000 30636086199 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-6730893/10000000 : ℝ)|^31≤(55744565859/100000000000 : ℝ)^21
          rw [show |(-6730893/10000000 : ℝ)|=(6730893/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6730893 10000000 55744565859 100000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (-11368071/100000000 : ℝ)*(X 2 0)+(14713631/25000000 : ℝ)*(X 2 1)+(62730307/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-11368071/100000000 : ℝ),(14713631/25000000 : ℝ),(62730307/100000000 : ℝ)] ![(403658232447/10000000000000 : ℝ),(2286236814823/5000000000000 : ℝ),(1004773289587/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-11368071/100000000 : ℝ)|^31≤(403658232447/10000000000000 : ℝ)^21
          rw [show |(-11368071/100000000 : ℝ)|=(11368071/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11368071 100000000 403658232447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(14713631/25000000 : ℝ)|^31≤(2286236814823/5000000000000 : ℝ)^21
          rw [show |(14713631/25000000 : ℝ)|=(14713631/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 14713631 25000000 2286236814823 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(62730307/100000000 : ℝ)|^31≤(1004773289587/2000000000000 : ℝ)^21
          rw [show |(62730307/100000000 : ℝ)|=(62730307/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62730307 100000000 1004773289587 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1775772502183152711/500000000000000000 : ℝ) := by
    linear_combination (35041511/100000000 : ℝ)*h54+(211923/50000000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(21373823/50000000 : ℝ)*h60+(161132477/100000000 : ℝ)*h68+(4681857/100000000 : ℝ)*h80+(4035527/50000000 : ℝ)*h82+(27331/25000 : ℝ)*h85+(4935739/12500000 : ℝ)*h88+(17277159/50000000 : ℝ)*h107+(8729761/12500000 : ℝ)*h111+(8883221/50000000 : ℝ)*h112+(43755267/100000000 : ℝ)*h113+(74629563/100000000 : ℝ)*h117+(39449459/50000000 : ℝ)*h119+(11838483/10000000 : ℝ)*f.sum+(7253470019/2500000000000000000 : ℝ)*((hB.1 0 0).2)+(1050233387/1000000000000000000 : ℝ)*((hB.1 0 1).1)+(12037701/10000000000000000 : ℝ)*((hB.1 0 2).1)+(3082866981/2500000000000000000 : ℝ)*((hB.1 1 0).1)+(5223669687/1000000000000000000 : ℝ)*((hB.1 1 1).1)+(4949173/2000000000000000 : ℝ)*((hB.1 1 2).2)+(7375377/1000000000000000 : ℝ)*((hB.1 2 0).2)+(24031911/10000000000000000 : ℝ)*((hB.1 2 1).1)+(9234059/10000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 1).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall296WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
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
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h106 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (465089/6250000 : ℝ)*(X 0 0)+(4341697/12500000 : ℝ)*(X 0 1)+(-669293/800000 : ℝ)*(X 0 2)+(465089/6250000 : ℝ)*(X 1 0)+(4341697/12500000 : ℝ)*(X 1 1)+(-669293/800000 : ℝ)*(X 1 2)+(465089/6250000 : ℝ)*(X 2 0)+(4341697/12500000 : ℝ)*(X 2 1)+(-669293/800000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(465089/6250000 : ℝ),(4341697/12500000 : ℝ),(-669293/800000 : ℝ)] ![(53987027581/2500000000000 : ℝ),(419844800499/2000000000000 : ℝ),(7684826302901/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(465089/6250000 : ℝ)|^31≤(53987027581/2500000000000 : ℝ)^21
          rw [show |(465089/6250000 : ℝ)|=(465089/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 465089 6250000 53987027581 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4341697/12500000 : ℝ)|^31≤(419844800499/2000000000000 : ℝ)^21
          rw [show |(4341697/12500000 : ℝ)|=(4341697/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4341697 12500000 419844800499 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-669293/800000 : ℝ)|^31≤(7684826302901/10000000000000 : ℝ)^21
          rw [show |(-669293/800000 : ℝ)|=(669293/800000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 669293 800000 7684826302901 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (-57333871/100000000 : ℝ)*(X 0 0)+(-1487697/6250000 : ℝ)*(X 0 1)+(-57333871/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-57333871/100000000 : ℝ),(-1487697/6250000 : ℝ),(-57333871/100000000 : ℝ)] ![(4399152426693/10000000000000 : ℝ),(600846790411/5000000000000 : ℝ),(4399152426693/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-57333871/100000000 : ℝ)|^31≤(4399152426693/10000000000000 : ℝ)^21
          rw [show |(-57333871/100000000 : ℝ)|=(57333871/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 57333871 100000000 4399152426693 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1487697/6250000 : ℝ)|^31≤(600846790411/5000000000000 : ℝ)^21
          rw [show |(-1487697/6250000 : ℝ)|=(1487697/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1487697 6250000 600846790411 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-57333871/100000000 : ℝ)|^31≤(4399152426693/10000000000000 : ℝ)^21
          rw [show |(-57333871/100000000 : ℝ)|=(57333871/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 57333871 100000000 4399152426693 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (74432579/100000000 : ℝ)*(X 1 0)+(15450989/50000000 : ℝ)*(X 1 1)+(-15450989/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(74432579/100000000 : ℝ),(15450989/50000000 : ℝ),(-15450989/50000000 : ℝ)] ![(1616731386281/2500000000000 : ℝ),(441634111909/2500000000000 : ℝ),(441634111909/2500000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(74432579/100000000 : ℝ)|^31≤(1616731386281/2500000000000 : ℝ)^21
          rw [show |(74432579/100000000 : ℝ)|=(74432579/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 74432579 100000000 1616731386281 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(15450989/50000000 : ℝ)|^31≤(441634111909/2500000000000 : ℝ)^21
          rw [show |(15450989/50000000 : ℝ)|=(15450989/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15450989 50000000 441634111909 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-15450989/50000000 : ℝ)|^31≤(441634111909/2500000000000 : ℝ)^21
          rw [show |(-15450989/50000000 : ℝ)|=(15450989/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15450989 50000000 441634111909 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (6474363/50000000 : ℝ)*(X 2 0)+(1208789/2000000 : ℝ)*(X 2 1)+(1208789/2000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(6474363/50000000 : ℝ),(1208789/2000000 : ℝ),(1208789/2000000 : ℝ)] ![(489190498397/10000000000000 : ℝ),(2377701952477/5000000000000 : ℝ),(2377701952477/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(6474363/50000000 : ℝ)|^31≤(489190498397/10000000000000 : ℝ)^21
          rw [show |(6474363/50000000 : ℝ)|=(6474363/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6474363 50000000 489190498397 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1208789/2000000 : ℝ)|^31≤(2377701952477/5000000000000 : ℝ)^21
          rw [show |(1208789/2000000 : ℝ)|=(1208789/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1208789 2000000 2377701952477 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1208789/2000000 : ℝ)|^31≤(2377701952477/5000000000000 : ℝ)^21
          rw [show |(1208789/2000000 : ℝ)|=(1208789/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1208789 2000000 2377701952477 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-53244117/100000000 : ℝ)*(X 0 0)+(1652911/25000000 : ℝ)*(X 0 1)+(-2179509/3125000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-53244117/100000000 : ℝ),(1652911/25000000 : ℝ),(-2179509/3125000 : ℝ)] ![(1971944965413/5000000000000 : ℝ),(90682203823/5000000000000 : ℝ),(4699795263/8000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-53244117/100000000 : ℝ)|^31≤(1971944965413/5000000000000 : ℝ)^21
          rw [show |(-53244117/100000000 : ℝ)|=(53244117/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 53244117 100000000 1971944965413 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1652911/25000000 : ℝ)|^31≤(90682203823/5000000000000 : ℝ)^21
          rw [show |(1652911/25000000 : ℝ)|=(1652911/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1652911 25000000 90682203823 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-2179509/3125000 : ℝ)|^31≤(4699795263/8000000000 : ℝ)^21
          rw [show |(-2179509/3125000 : ℝ)|=(2179509/3125000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2179509 3125000 4699795263 8000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (-10971429/50000000 : ℝ)*(X 2 0)+(6714853/12500000 : ℝ)*(X 2 1)+(1550139/2500000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-10971429/50000000 : ℝ),(6714853/12500000 : ℝ),(1550139/2500000 : ℝ)] ![(1065671335819/10000000000000 : ℝ),(3995906379513/10000000000000 : ℝ),(617302579877/1250000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-10971429/50000000 : ℝ)|^31≤(1065671335819/10000000000000 : ℝ)^21
          rw [show |(-10971429/50000000 : ℝ)|=(10971429/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10971429 50000000 1065671335819 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6714853/12500000 : ℝ)|^31≤(3995906379513/10000000000000 : ℝ)^21
          rw [show |(6714853/12500000 : ℝ)|=(6714853/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6714853 12500000 3995906379513 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1550139/2500000 : ℝ)|^31≤(617302579877/1250000000000 : ℝ)^21
          rw [show |(1550139/2500000 : ℝ)|=(1550139/2500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1550139 2500000 617302579877 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (539863136136445953/160000000000000000 : ℝ) := by
    linear_combination (4985793/10000000 : ℝ)*h34+(3547363/6250000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(3519647/20000000 : ℝ)*h60+(4018797/3125000 : ℝ)*h68+(27331/25000 : ℝ)*h85+(1212581/4000000 : ℝ)*h88+(6390951/50000000 : ℝ)*h106+(3160379/4000000 : ℝ)*h111+(222931/10000000 : ℝ)*h112+(3855373/6250000 : ℝ)*h113+(734107/50000000 : ℝ)*h114+(25595989/50000000 : ℝ)*h115+(20128689/20000000 : ℝ)*h117+(30964979/100000000 : ℝ)*h119+(112471483/100000000 : ℝ)*f.sum+(1689042281/800000000000000000 : ℝ)*((hB.1 0 0).2)+(102331071/64000000000000000 : ℝ)*((hB.1 0 1).1)+(2828547/500000000000000 : ℝ)*((hB.1 0 2).2)+(2089285639/800000000000000000 : ℝ)*((hB.1 1 0).1)+(42877407/64000000000000000 : ℝ)*((hB.1 1 1).1)+(30513657/10000000000000000 : ℝ)*((hB.1 1 2).2)+(143743/5000000000000000 : ℝ)*((hB.1 2 0).1)+(42320357/10000000000000000 : ℝ)*((hB.1 2 1).2)+(69898927/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall298WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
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
  have h77 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h106 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-31259459/50000000 : ℝ)*(X 0 0)+(-83413/25000000 : ℝ)*(X 0 1)+(-31259459/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-31259459/50000000 : ℝ),(-83413/25000000 : ℝ),(-31259459/50000000 : ℝ)] ![(2499447703077/5000000000000 : ℝ),(2207546171/10000000000000 : ℝ),(2499447703077/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-31259459/50000000 : ℝ)|^31≤(2499447703077/5000000000000 : ℝ)^21
          rw [show |(-31259459/50000000 : ℝ)|=(31259459/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31259459 50000000 2499447703077 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-83413/25000000 : ℝ)|^31≤(2207546171/10000000000000 : ℝ)^21
          rw [show |(-83413/25000000 : ℝ)|=(83413/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 83413 25000000 2207546171 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-31259459/50000000 : ℝ)|^31≤(2499447703077/5000000000000 : ℝ)^21
          rw [show |(-31259459/50000000 : ℝ)|=(31259459/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31259459 50000000 2499447703077 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (18951977/100000000 : ℝ)*(X 2 0)+(44010579/50000000 : ℝ)*(X 2 1)+(18951977/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(18951977/100000000 : ℝ),(44010579/50000000 : ℝ),(18951977/100000000 : ℝ)] ![(858381764483/10000000000000 : ℝ),(4141617397929/5000000000000 : ℝ),(858381764483/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(18951977/100000000 : ℝ)|^31≤(858381764483/10000000000000 : ℝ)^21
          rw [show |(18951977/100000000 : ℝ)|=(18951977/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 18951977 100000000 858381764483 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(44010579/50000000 : ℝ)|^31≤(4141617397929/5000000000000 : ℝ)^21
          rw [show |(44010579/50000000 : ℝ)|=(44010579/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 44010579 50000000 4141617397929 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(18951977/100000000 : ℝ)|^31≤(858381764483/10000000000000 : ℝ)^21
          rw [show |(18951977/100000000 : ℝ)|=(18951977/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 18951977 100000000 858381764483 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (17652093995725803/5000000000000000 : ℝ) := by
    linear_combination (16659371/100000000 : ℝ)*h0+(116659371/100000000 : ℝ)*h34+(74389827/100000000 : ℝ)*h54+(1549527/20000000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(44328013/50000000 : ℝ)*h68+(1500129/10000000 : ℝ)*h77+(27331/25000 : ℝ)*h85+(4617499/100000000 : ℝ)*h98+(29079733/50000000 : ℝ)*h102+(735091/100000000 : ℝ)*h106+(27331/25000 : ℝ)*h111+(220316687/100000000 : ℝ)*h113+(40880351/100000000 : ℝ)*h115+(25914329/25000000 : ℝ)*f.sum+(339071/1250000000000000 : ℝ)*((hB.1 0 0).2)+(812731/2500000000000000 : ℝ)*((hB.1 0 1).2)+(339071/1250000000000000 : ℝ)*((hB.1 0 2).2)+(7063951/5000000000000000 : ℝ)*((hB.1 1 0).2)+(30685517/10000000000000000 : ℝ)*((hB.1 1 1).1)+(3311523/2000000000000000 : ℝ)*((hB.1 1 2).2)+(28096073/10000000000000000 : ℝ)*((hB.1 2 0).2)+(6407349/2000000000000000 : ℝ)*((hB.1 2 1).1)+(5878159/1000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall300WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,true,true]]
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
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h64 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(N 2)+(-1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    linarith only [f.reverse 1 0 2 (by decide) (by decide) (by decide)]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h83 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 2 0)+(-1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := signed_main_le_norm hp₁ X orders signs 1
    change _ ≤ P 1 at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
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
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (13666623/25000000 : ℝ)*(X 1 0)+(31287809/100000000 : ℝ)*(X 1 1)+(13666623/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(13666623/25000000 : ℝ),(31287809/100000000 : ℝ),(13666623/25000000 : ℝ)] ![(4100402992059/10000000000000 : ℝ),(359838477553/2000000000000 : ℝ),(4100402992059/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(13666623/25000000 : ℝ)|^31≤(4100402992059/10000000000000 : ℝ)^21
          rw [show |(13666623/25000000 : ℝ)|=(13666623/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13666623 25000000 4100402992059 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(31287809/100000000 : ℝ)|^31≤(359838477553/2000000000000 : ℝ)^21
          rw [show |(31287809/100000000 : ℝ)|=(31287809/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31287809 100000000 359838477553 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(13666623/25000000 : ℝ)|^31≤(4100402992059/10000000000000 : ℝ)^21
          rw [show |(13666623/25000000 : ℝ)|=(13666623/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13666623 25000000 4100402992059 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16974686896238387703/5000000000000000000 : ℝ) := by
    linear_combination (11938587/100000000 : ℝ)*h34+(2017307/1562500 : ℝ)*h43+(8926029/100000000 : ℝ)*h55+(4004487/100000000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(13055977/20000000 : ℝ)*h60+(4004487/100000000 : ℝ)*h64+(48899719/100000000 : ℝ)*h81+(3149531/10000000 : ℝ)*h83+(36205949/25000000 : ℝ)*h85+(2847691/12500000 : ℝ)*h88+(10842941/100000000 : ℝ)*h98+(37767809/50000000 : ℝ)*h103+(10817809/12500000 : ℝ)*h111+(178444459/100000000 : ℝ)*h114+(56582287/50000000 : ℝ)*f.sum+(11273997903/1000000000000000000 : ℝ)*((hB.1 0 0).2)+(37204962371/10000000000000000000 : ℝ)*((hB.1 0 1).1)+(5304965071/5000000000000000000 : ℝ)*((hB.1 0 2).1)+(2237215103/1000000000000000000 : ℝ)*((hB.1 1 0).2)+(11538342239/2500000000000000000 : ℝ)*((hB.1 1 1).1)+(26189787/10000000000000000 : ℝ)*((hB.1 1 2).2)+(1/100000000 : ℝ)*((hB.1 2 0).2)+(13921545683/2000000000000000000 : ℝ)*((hB.1 2 1).1)+(2973842429/5000000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.2.1 1).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall301WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,1,0]]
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
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(51984209979/200000000000 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-51086761/100000000 : ℝ)*(X 0 0)+(-51086761/100000000 : ℝ)*(X 0 1)+(39935027/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-51086761/100000000 : ℝ),(-51086761/100000000 : ℝ),(39935027/100000000 : ℝ)] ![(3710287741777/10000000000000 : ℝ),(3710287741777/10000000000000 : ℝ),(644855716499/2500000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-51086761/100000000 : ℝ)|^31≤(3710287741777/10000000000000 : ℝ)^21
          rw [show |(-51086761/100000000 : ℝ)|=(51086761/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51086761 100000000 3710287741777 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-51086761/100000000 : ℝ)|^31≤(3710287741777/10000000000000 : ℝ)^21
          rw [show |(-51086761/100000000 : ℝ)|=(51086761/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51086761 100000000 3710287741777 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(39935027/100000000 : ℝ)|^31≤(644855716499/2500000000000 : ℝ)^21
          rw [show |(39935027/100000000 : ℝ)|=(39935027/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 39935027 100000000 644855716499 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (7316183/12500000 : ℝ)*(X 1 0)+(2500267/12500000 : ℝ)*(X 1 1)+(7316183/12500000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(7316183/12500000 : ℝ),(2500267/12500000 : ℝ),(7316183/12500000 : ℝ)] ![(4535242582521/10000000000000 : ℝ),(929513287469/10000000000000 : ℝ),(4535242582521/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(7316183/12500000 : ℝ)|^31≤(4535242582521/10000000000000 : ℝ)^21
          rw [show |(7316183/12500000 : ℝ)|=(7316183/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7316183 12500000 4535242582521 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2500267/12500000 : ℝ)|^31≤(929513287469/10000000000000 : ℝ)^21
          rw [show |(2500267/12500000 : ℝ)|=(2500267/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2500267 12500000 929513287469 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(7316183/12500000 : ℝ)|^31≤(4535242582521/10000000000000 : ℝ)^21
          rw [show |(7316183/12500000 : ℝ)|=(7316183/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7316183 12500000 4535242582521 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (14012057/100000000 : ℝ)*(X 2 0)+(30089489/50000000 : ℝ)*(X 2 1)+(-30089489/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(14012057/100000000 : ℝ),(30089489/50000000 : ℝ),(-30089489/50000000 : ℝ)] ![(54963480539/1000000000000 : ℝ),(945036367729/2000000000000 : ℝ),(945036367729/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(14012057/100000000 : ℝ)|^31≤(54963480539/1000000000000 : ℝ)^21
          rw [show |(14012057/100000000 : ℝ)|=(14012057/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 14012057 100000000 54963480539 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(30089489/50000000 : ℝ)|^31≤(945036367729/2000000000000 : ℝ)^21
          rw [show |(30089489/50000000 : ℝ)|=(30089489/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30089489 50000000 945036367729 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-30089489/50000000 : ℝ)|^31≤(945036367729/2000000000000 : ℝ)^21
          rw [show |(-30089489/50000000 : ℝ)|=(30089489/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30089489 50000000 945036367729 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (35282610727792337433/10000000000000000000 : ℝ) := by
    linear_combination (1762689/20000000 : ℝ)*h34+(25930179/50000000 : ℝ)*h43+(21070897/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(32379053/50000000 : ℝ)*h60+(4352827/50000000 : ℝ)*h61+(21340343/50000000 : ℝ)*h68+(1522153/5000000 : ℝ)*h81+(50309173/50000000 : ℝ)*h85+(26428449/100000000 : ℝ)*h88+(20344861/100000000 : ℝ)*h103+(82895551/100000000 : ℝ)*h111+(16464033/25000000 : ℝ)*h113+(139686119/100000000 : ℝ)*h114+(12425947/20000000 : ℝ)*h115+(21780609/20000000 : ℝ)*f.sum+(6296523617/8000000000000000000 : ℝ)*((hB.1 0 0).1)+(13183649529/5000000000000000000 : ℝ)*((hB.1 0 1).2)+(77362598633/10000000000000000000 : ℝ)*((hB.1 0 2).2)+(34360541983/8000000000000000000 : ℝ)*((hB.1 1 0).2)+(56865075429/20000000000000000000 : ℝ)*((hB.1 1 1).1)+(43247399/10000000000000000 : ℝ)*((hB.1 1 2).2)+(2357021/2000000000000000 : ℝ)*((hB.1 2 0).2)+(18165826709/4000000000000000000 : ℝ)*((hB.1 2 1).2)+(59166607633/10000000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall302WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,1,0]]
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
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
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
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(51984209979/200000000000 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-78296659/100000000 : ℝ)*(X 0 0)+(-3482111/12500000 : ℝ)*(X 0 1)+(3482111/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-78296659/100000000 : ℝ),(-3482111/12500000 : ℝ),(3482111/12500000 : ℝ)] ![(3484293842253/5000000000000 : ℝ),(1515705364353/10000000000000 : ℝ),(1515705364353/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-78296659/100000000 : ℝ)|^31≤(3484293842253/5000000000000 : ℝ)^21
          rw [show |(-78296659/100000000 : ℝ)|=(78296659/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 78296659 100000000 3484293842253 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3482111/12500000 : ℝ)|^31≤(1515705364353/10000000000000 : ℝ)^21
          rw [show |(-3482111/12500000 : ℝ)|=(3482111/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3482111 12500000 1515705364353 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3482111/12500000 : ℝ)|^31≤(1515705364353/10000000000000 : ℝ)^21
          rw [show |(3482111/12500000 : ℝ)|=(3482111/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3482111 12500000 1515705364353 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (58304829/100000000 : ℝ)*(X 1 0)+(10372033/50000000 : ℝ)*(X 1 1)+(58304829/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(58304829/100000000 : ℝ),(10372033/50000000 : ℝ),(58304829/100000000 : ℝ)] ![(4509571245447/10000000000000 : ℝ),(61303500923/625000000000 : ℝ),(4509571245447/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(10372033/50000000 : ℝ)|^31≤(61303500923/625000000000 : ℝ)^21
          rw [show |(10372033/50000000 : ℝ)|=(10372033/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10372033 50000000 61303500923 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (7389859/100000000 : ℝ)*(X 2 0)+(61619749/100000000 : ℝ)*(X 2 1)+(-61619749/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(7389859/100000000 : ℝ),(61619749/100000000 : ℝ),(-61619749/100000000 : ℝ)] ![(213742784379/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(7389859/100000000 : ℝ)|^31≤(213742784379/10000000000000 : ℝ)^21
          rw [show |(7389859/100000000 : ℝ)|=(7389859/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7389859 100000000 213742784379 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(-61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1673466961176351147/500000000000000000 : ℝ) := by
    linear_combination (26189193/50000000 : ℝ)*h34+(2109787/100000000 : ℝ)*h43+(7288743/20000000 : ℝ)*h55+(3422051/100000000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(23810807/50000000 : ℝ)*h60+(50363/2500000 : ℝ)*h61+(248219/20000000 : ℝ)*h80+(2306971/6250000 : ℝ)*h81+(2682737/2500000 : ℝ)*h85+(719639/2000000 : ℝ)*h103+(27331/25000 : ℝ)*h111+(79909269/50000000 : ℝ)*h113+(159186073/100000000 : ℝ)*h114+(7356799/10000000 : ℝ)*h115+(5477497/5000000 : ℝ)*f.sum+(44893073/10000000000000000 : ℝ)*((hB.1 0 0).1)+(20377559/200000000000000000 : ℝ)*((hB.1 0 1).1)+(804080277/500000000000000000 : ℝ)*((hB.1 0 2).2)+(4498967/2500000000000000 : ℝ)*((hB.1 1 0).2)+(2296409/5000000000000000 : ℝ)*((hB.1 1 1).1)+(25555549/5000000000000000 : ℝ)*((hB.1 1 2).2)+(2698659/1000000000000000 : ℝ)*((hB.1 2 0).2)+(417978719/200000000000000000 : ℝ)*((hB.1 2 1).1)+(1213173727/500000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).1)+(1/100000000 : ℝ)*((hB.2.1 1).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall305WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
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
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(51984209979/200000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-57333871/100000000 : ℝ)*(X 0 0)+(-1487697/6250000 : ℝ)*(X 0 1)+(-57333871/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-57333871/100000000 : ℝ),(-1487697/6250000 : ℝ),(-57333871/100000000 : ℝ)] ![(4399152426693/10000000000000 : ℝ),(600846790411/5000000000000 : ℝ),(4399152426693/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-57333871/100000000 : ℝ)|^31≤(4399152426693/10000000000000 : ℝ)^21
          rw [show |(-57333871/100000000 : ℝ)|=(57333871/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 57333871 100000000 4399152426693 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1487697/6250000 : ℝ)|^31≤(600846790411/5000000000000 : ℝ)^21
          rw [show |(-1487697/6250000 : ℝ)|=(1487697/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1487697 6250000 600846790411 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-57333871/100000000 : ℝ)|^31≤(4399152426693/10000000000000 : ℝ)^21
          rw [show |(-57333871/100000000 : ℝ)|=(57333871/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 57333871 100000000 4399152426693 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (6474363/50000000 : ℝ)*(X 2 0)+(1208789/2000000 : ℝ)*(X 2 1)+(1208789/2000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(6474363/50000000 : ℝ),(1208789/2000000 : ℝ),(1208789/2000000 : ℝ)] ![(489190498397/10000000000000 : ℝ),(2377701952477/5000000000000 : ℝ),(2377701952477/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(6474363/50000000 : ℝ)|^31≤(489190498397/10000000000000 : ℝ)^21
          rw [show |(6474363/50000000 : ℝ)|=(6474363/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6474363 50000000 489190498397 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1208789/2000000 : ℝ)|^31≤(2377701952477/5000000000000 : ℝ)^21
          rw [show |(1208789/2000000 : ℝ)|=(1208789/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1208789 2000000 2377701952477 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1208789/2000000 : ℝ)|^31≤(2377701952477/5000000000000 : ℝ)^21
          rw [show |(1208789/2000000 : ℝ)|=(1208789/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1208789 2000000 2377701952477 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-52734141/100000000 : ℝ)*(X 0 0)+(1466817/25000000 : ℝ)*(X 0 1)+(-70425919/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-52734141/100000000 : ℝ),(1466817/25000000 : ℝ),(-70425919/100000000 : ℝ)] ![(3888254418567/10000000000000 : ℝ),(152046645533/10000000000000 : ℝ),(372481079933/625000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-52734141/100000000 : ℝ)|^31≤(3888254418567/10000000000000 : ℝ)^21
          rw [show |(-52734141/100000000 : ℝ)|=(52734141/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 52734141 100000000 3888254418567 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1466817/25000000 : ℝ)|^31≤(152046645533/10000000000000 : ℝ)^21
          rw [show |(1466817/25000000 : ℝ)|=(1466817/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1466817 25000000 152046645533 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-70425919/100000000 : ℝ)|^31≤(372481079933/625000000000 : ℝ)^21
          rw [show |(-70425919/100000000 : ℝ)|=(70425919/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 70425919 100000000 372481079933 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (4629821/5000000 : ℝ)*(X 1 0)+(-10302397/100000000 : ℝ)*(X 1 1)+(-8446261/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(4629821/5000000 : ℝ),(-10302397/100000000 : ℝ),(-8446261/50000000 : ℝ)] ![(1115826531217/1250000000000 : ℝ),(349067078669/10000000000000 : ℝ),(181079786939/2500000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(4629821/5000000 : ℝ)|^31≤(1115826531217/1250000000000 : ℝ)^21
          rw [show |(4629821/5000000 : ℝ)|=(4629821/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4629821 5000000 1115826531217 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-10302397/100000000 : ℝ)|^31≤(349067078669/10000000000000 : ℝ)^21
          rw [show |(-10302397/100000000 : ℝ)|=(10302397/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10302397 100000000 349067078669 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-8446261/50000000 : ℝ)|^31≤(181079786939/2500000000000 : ℝ)^21
          rw [show |(-8446261/50000000 : ℝ)|=(8446261/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8446261 50000000 181079786939 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (-26476549/100000000 : ℝ)*(X 2 0)+(21081921/50000000 : ℝ)*(X 2 1)+(69134749/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-26476549/100000000 : ℝ),(21081921/50000000 : ℝ),(69134749/100000000 : ℝ)] ![(87884741517/625000000000 : ℝ),(2794732604629/10000000000000 : ℝ),(5799109887233/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-26476549/100000000 : ℝ)|^31≤(87884741517/625000000000 : ℝ)^21
          rw [show |(-26476549/100000000 : ℝ)|=(26476549/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26476549 100000000 87884741517 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(21081921/50000000 : ℝ)|^31≤(2794732604629/10000000000000 : ℝ)^21
          rw [show |(21081921/50000000 : ℝ)|=(21081921/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21081921 50000000 2794732604629 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(69134749/100000000 : ℝ)|^31≤(5799109887233/10000000000000 : ℝ)^21
          rw [show |(69134749/100000000 : ℝ)|=(69134749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 69134749 100000000 5799109887233 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (6641789169381032001/2000000000000000000 : ℝ) := by
    linear_combination (35769423/50000000 : ℝ)*h34+(67963603/100000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(2461241/25000000 : ℝ)*h60+(103899031/100000000 : ℝ)*h68+(27331/25000 : ℝ)*h85+(1861619/10000000 : ℝ)*h88+(3264897/100000000 : ℝ)*h102+(6553307/100000000 : ℝ)*h107+(9070781/10000000 : ℝ)*h111+(35202617/50000000 : ℝ)*h113+(59645119/100000000 : ℝ)*h115+(6989381/6250000 : ℝ)*h117+(16642417/100000000 : ℝ)*h118+(14585139/50000000 : ℝ)*h119+(27674121/25000000 : ℝ)*f.sum+(2648333373/800000000000000000 : ℝ)*((hB.1 0 0).2)+(7693967401/2000000000000000000 : ℝ)*((hB.1 0 1).2)+(33347/500000000000000 : ℝ)*((hB.1 0 2).2)+(3549494173/800000000000000000 : ℝ)*((hB.1 1 0).2)+(10391605801/2000000000000000000 : ℝ)*((hB.1 1 1).2)+(11863289/10000000000000000 : ℝ)*((hB.1 1 2).2)+(2089443/2500000000000000 : ℝ)*((hB.1 2 0).1)+(22197087/10000000000000000 : ℝ)*((hB.1 2 1).2)+(929851/2000000000000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall306WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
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
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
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
  have h113 : (-702189/1250000 : ℝ)*(X 0 0)+(-13597979/50000000 : ℝ)*(X 0 1)+(-702189/1250000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-702189/1250000 : ℝ),(-13597979/50000000 : ℝ),(-702189/1250000 : ℝ)] ![(213426948703/500000000000 : ℝ),(292584099201/2000000000000 : ℝ),(213426948703/500000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-702189/1250000 : ℝ)|^31≤(213426948703/500000000000 : ℝ)^21
          rw [show |(-702189/1250000 : ℝ)|=(702189/1250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 702189 1250000 213426948703 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-13597979/50000000 : ℝ)|^31≤(292584099201/2000000000000 : ℝ)^21
          rw [show |(-13597979/50000000 : ℝ)|=(13597979/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13597979 50000000 292584099201 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-702189/1250000 : ℝ)|^31≤(213426948703/500000000000 : ℝ)^21
          rw [show |(-702189/1250000 : ℝ)|=(702189/1250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 702189 1250000 213426948703 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (2761841/4000000 : ℝ)*(X 1 0)+(11294619/50000000 : ℝ)*(X 1 1)+(-45226663/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2761841/4000000 : ℝ),(11294619/50000000 : ℝ),(-45226663/100000000 : ℝ)] ![(723515877583/1250000000000 : ℝ),(1112335165901/10000000000000 : ℝ),(774884043481/2500000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2761841/4000000 : ℝ)|^31≤(723515877583/1250000000000 : ℝ)^21
          rw [show |(2761841/4000000 : ℝ)|=(2761841/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2761841 4000000 723515877583 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(11294619/50000000 : ℝ)|^31≤(1112335165901/10000000000000 : ℝ)^21
          rw [show |(11294619/50000000 : ℝ)|=(11294619/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11294619 50000000 1112335165901 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-45226663/100000000 : ℝ)|^31≤(774884043481/2500000000000 : ℝ)^21
          rw [show |(-45226663/100000000 : ℝ)|=(45226663/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 45226663 100000000 774884043481 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (11294619/50000000 : ℝ)*(X 2 0)+(2761841/4000000 : ℝ)*(X 2 1)+(45226663/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(11294619/50000000 : ℝ),(2761841/4000000 : ℝ),(45226663/100000000 : ℝ)] ![(1112335165901/10000000000000 : ℝ),(723515877583/1250000000000 : ℝ),(774884043481/2500000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(11294619/50000000 : ℝ)|^31≤(1112335165901/10000000000000 : ℝ)^21
          rw [show |(11294619/50000000 : ℝ)|=(11294619/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11294619 50000000 1112335165901 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2761841/4000000 : ℝ)|^31≤(723515877583/1250000000000 : ℝ)^21
          rw [show |(2761841/4000000 : ℝ)|=(2761841/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2761841 4000000 723515877583 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(45226663/100000000 : ℝ)|^31≤(774884043481/2500000000000 : ℝ)^21
          rw [show |(45226663/100000000 : ℝ)|=(45226663/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 45226663 100000000 774884043481 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-56509143/100000000 : ℝ)*(X 0 0)+(4965709/100000000 : ℝ)*(X 0 1)+(-8414257/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-56509143/100000000 : ℝ),(4965709/100000000 : ℝ),(-8414257/12500000 : ℝ)] ![(34448475221/80000000000 : ℝ),(118855686089/10000000000000 : ℝ),(5575083284503/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-56509143/100000000 : ℝ)|^31≤(34448475221/80000000000 : ℝ)^21
          rw [show |(-56509143/100000000 : ℝ)|=(56509143/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 56509143 100000000 34448475221 80000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4965709/100000000 : ℝ)|^31≤(118855686089/10000000000000 : ℝ)^21
          rw [show |(4965709/100000000 : ℝ)|=(4965709/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4965709 100000000 118855686089 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-8414257/12500000 : ℝ)|^31≤(5575083284503/10000000000000 : ℝ)^21
          rw [show |(-8414257/12500000 : ℝ)|=(8414257/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8414257 12500000 5575083284503 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (11416683/12500000 : ℝ)*(X 1 0)+(-4239821/25000000 : ℝ)*(X 1 1)+(-2713131/20000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(11416683/12500000 : ℝ),(-4239821/25000000 : ℝ),(-2713131/20000000 : ℝ)] ![(1093433284361/1250000000000 : ℝ),(5828391237/80000000000 : ℝ),(261991576653/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(11416683/12500000 : ℝ)|^31≤(1093433284361/1250000000000 : ℝ)^21
          rw [show |(11416683/12500000 : ℝ)|=(11416683/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11416683 12500000 1093433284361 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4239821/25000000 : ℝ)|^31≤(5828391237/80000000000 : ℝ)^21
          rw [show |(-4239821/25000000 : ℝ)|=(4239821/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4239821 25000000 5828391237 80000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-2713131/20000000 : ℝ)|^31≤(261991576653/5000000000000 : ℝ)^21
          rw [show |(-2713131/20000000 : ℝ)|=(2713131/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2713131 20000000 261991576653 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (-8937/78125 : ℝ)*(X 2 0)+(67351313/100000000 : ℝ)*(X 2 1)+(13468503/25000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-8937/78125 : ℝ),(67351313/100000000 : ℝ),(13468503/25000000 : ℝ)] ![(4074005377/100000000000 : ℝ),(44637111707/80000000000 : ℝ),(2006479434917/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-8937/78125 : ℝ)|^31≤(4074005377/100000000000 : ℝ)^21
          rw [show |(-8937/78125 : ℝ)|=(8937/78125 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8937 78125 4074005377 100000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(67351313/100000000 : ℝ)|^31≤(44637111707/80000000000 : ℝ)^21
          rw [show |(67351313/100000000 : ℝ)|=(67351313/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 67351313 100000000 44637111707 80000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(13468503/25000000 : ℝ)|^31≤(2006479434917/5000000000000 : ℝ)^21
          rw [show |(13468503/25000000 : ℝ)|=(13468503/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13468503 25000000 2006479434917 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16632765147584991/5000000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(72194519/100000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(17402969/100000000 : ℝ)*h68+(16996517/100000000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(14677759/100000000 : ℝ)*h102+(10213937/100000000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(7569313/20000000 : ℝ)*h113+(3565217/25000000 : ℝ)*h114+(16170963/50000000 : ℝ)*h115+(86519267/50000000 : ℝ)*h117+(39610631/50000000 : ℝ)*h118+(31932707/50000000 : ℝ)*h119+(110885099/100000000 : ℝ)*f.sum+(23778453/10000000000000000 : ℝ)*((hB.1 0 0).1)+(17239181/10000000000000000 : ℝ)*((hB.1 0 1).2)+(6212303/5000000000000000 : ℝ)*((hB.1 0 2).2)+(45918883/10000000000000000 : ℝ)*((hB.1 1 0).1)+(19413/4882812500000 : ℝ)*((hB.1 1 1).2)+(3362291/10000000000000000 : ℝ)*((hB.1 1 2).1)+(374337/2500000000000000 : ℝ)*((hB.1 2 0).1)+(16903019/10000000000000000 : ℝ)*((hB.1 2 1).1)+(37508389/10000000000000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall308WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h80 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-31117527/50000000 : ℝ)*(X 0 0)+(-3440461/100000000 : ℝ)*(X 0 1)+(-31117527/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-31117527/50000000 : ℝ),(-3440461/100000000 : ℝ),(-31117527/50000000 : ℝ)] ![(620678277147/1250000000000 : ℝ),(8643257123/1250000000000 : ℝ),(620678277147/1250000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-31117527/50000000 : ℝ)|^31≤(620678277147/1250000000000 : ℝ)^21
          rw [show |(-31117527/50000000 : ℝ)|=(31117527/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31117527 50000000 620678277147 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3440461/100000000 : ℝ)|^31≤(8643257123/1250000000000 : ℝ)^21
          rw [show |(-3440461/100000000 : ℝ)|=(3440461/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3440461 100000000 8643257123 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-31117527/50000000 : ℝ)|^31≤(620678277147/1250000000000 : ℝ)^21
          rw [show |(-31117527/50000000 : ℝ)|=(31117527/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31117527 50000000 620678277147 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-87461039/100000000 : ℝ)*(X 0 0)+(143781/25000000 : ℝ)*(X 0 1)+(-6234763/20000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-87461039/100000000 : ℝ),(143781/25000000 : ℝ),(-6234763/20000000 : ℝ)] ![(1641108557023/2000000000000 : ℝ),(4931525111/10000000000000 : ℝ),(1789524097029/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-87461039/100000000 : ℝ)|^31≤(1641108557023/2000000000000 : ℝ)^21
          rw [show |(-87461039/100000000 : ℝ)|=(87461039/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 87461039 100000000 1641108557023 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(143781/25000000 : ℝ)|^31≤(4931525111/10000000000000 : ℝ)^21
          rw [show |(143781/25000000 : ℝ)|=(143781/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 143781 25000000 4931525111 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-6234763/20000000 : ℝ)|^31≤(1789524097029/10000000000000 : ℝ)^21
          rw [show |(-6234763/20000000 : ℝ)|=(6234763/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6234763 20000000 1789524097029 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (61505467/100000000 : ℝ)*(X 1 0)+(1270859/2000000 : ℝ)*(X 1 1)+(16317/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(61505467/100000000 : ℝ),(1270859/2000000 : ℝ),(16317/100000000 : ℝ)] ![(4879737321403/10000000000000 : ℝ),(5120235447079/10000000000000 : ℝ),(5130571/2000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(61505467/100000000 : ℝ)|^31≤(4879737321403/10000000000000 : ℝ)^21
          rw [show |(61505467/100000000 : ℝ)|=(61505467/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61505467 100000000 4879737321403 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1270859/2000000 : ℝ)|^31≤(5120235447079/10000000000000 : ℝ)^21
          rw [show |(1270859/2000000 : ℝ)|=(1270859/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1270859 2000000 5120235447079 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(16317/100000000 : ℝ)|^31≤(5130571/2000000000000 : ℝ)^21
          rw [show |(16317/100000000 : ℝ)|=(16317/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 16317 100000000 5130571 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (4751041/10000000 : ℝ)*(X 2 0)+(-4751041/10000000 : ℝ)*(X 2 1)+(-4751041/10000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(4751041/10000000 : ℝ),(-4751041/10000000 : ℝ),(-4751041/10000000 : ℝ)] ![(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (14156794704395865177/4000000000000000000 : ℝ) := by
    linear_combination (7205271/50000000 : ℝ)*h0+(4721/80000 : ℝ)*h35+(555471/50000000 : ℝ)*h54+(413691/400000 : ℝ)*h59+(57205271/50000000 : ℝ)*h60+(9674273/100000000 : ℝ)*h61+(46325793/50000000 : ℝ)*h80+(99649727/100000000 : ℝ)*h85+(80165801/100000000 : ℝ)*h99+(108009/5000000 : ℝ)*h103+(27331/25000 : ℝ)*h111+(10208539/20000000 : ℝ)*h113+(45126001/100000000 : ℝ)*h115+(214352261/100000000 : ℝ)*h116+(1588293/20000000 : ℝ)*h117+(45133723/50000000 : ℝ)*f.sum+(1122333/10000000000000000 : ℝ)*((hB.1 0 0).1)+(21553052609/8000000000000000000 : ℝ)*((hB.1 0 1).2)+(7155434267/20000000000000000000 : ℝ)*((hB.1 0 2).2)+(29438789/10000000000000000 : ℝ)*((hB.1 1 0).1)+(214457111/80000000000000000 : ℝ)*((hB.1 1 1).1)+(63218617/160000000000000000 : ℝ)*((hB.1 1 2).1)+(836987/200000000000000 : ℝ)*((hB.1 2 0).2)+(4889204709/8000000000000000000 : ℝ)*((hB.1 2 1).2)+(9759174429/10000000000000000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall309WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,true,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h80 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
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
  have h106 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (2588861/5000000 : ℝ)*(X 1 0)+(2588861/5000000 : ℝ)*(X 1 1)+(7672491/20000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2588861/5000000 : ℝ),(2588861/5000000 : ℝ),(7672491/20000000 : ℝ)] ![(3784550580057/10000000000000 : ℝ),(3784550580057/10000000000000 : ℝ),(486179423523/2000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2588861/5000000 : ℝ)|^31≤(3784550580057/10000000000000 : ℝ)^21
          rw [show |(2588861/5000000 : ℝ)|=(2588861/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2588861 5000000 3784550580057 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2588861/5000000 : ℝ)|^31≤(3784550580057/10000000000000 : ℝ)^21
          rw [show |(2588861/5000000 : ℝ)|=(2588861/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2588861 5000000 3784550580057 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(7672491/20000000 : ℝ)|^31≤(486179423523/2000000000000 : ℝ)^21
          rw [show |(7672491/20000000 : ℝ)|=(7672491/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7672491 20000000 486179423523 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-120513/25000000 : ℝ)*(X 2 0)+(-11373921/12500000 : ℝ)*(X 2 1)+(-783341/3125000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-120513/25000000 : ℝ),(-11373921/12500000 : ℝ),(-783341/3125000 : ℝ)] ![(1900094799/5000000000000 : ℝ),(8699143149987/10000000000000 : ℝ),(1297054956223/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-120513/25000000 : ℝ)|^31≤(1900094799/5000000000000 : ℝ)^21
          rw [show |(-120513/25000000 : ℝ)|=(120513/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 120513 25000000 1900094799 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-11373921/12500000 : ℝ)|^31≤(8699143149987/10000000000000 : ℝ)^21
          rw [show |(-11373921/12500000 : ℝ)|=(11373921/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11373921 12500000 8699143149987 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-783341/3125000 : ℝ)|^31≤(1297054956223/10000000000000 : ℝ)^21
          rw [show |(-783341/3125000 : ℝ)|=(783341/3125000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 783341 3125000 1297054956223 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (-99933451/100000000 : ℝ)*(X 0 0)+(917107/100000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-99933451/100000000 : ℝ),(917107/100000000 : ℝ),(0 : ℝ)] ![(4995088828389/5000000000000 : ℝ),(1227591393/1250000000000 : ℝ),(1/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-99933451/100000000 : ℝ)|^31≤(4995088828389/5000000000000 : ℝ)^21
          rw [show |(-99933451/100000000 : ℝ)|=(99933451/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 99933451 100000000 4995088828389 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(917107/100000000 : ℝ)|^31≤(1227591393/1250000000000 : ℝ)^21
          rw [show |(917107/100000000 : ℝ)|=(917107/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 917107 100000000 1227591393 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(0 : ℝ)|^31≤(1/10000000000000 : ℝ)^21
          rw [show |(0 : ℝ)|=(0 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 0 1 1 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (11952143/20000000 : ℝ)*(X 1 0)+(8154833/12500000 : ℝ)*(X 1 1)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(11952143/20000000 : ℝ),(8154833/12500000 : ℝ),(0 : ℝ)] ![(4676781833559/10000000000000 : ℝ),(2661608278083/5000000000000 : ℝ),(1/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(11952143/20000000 : ℝ)|^31≤(4676781833559/10000000000000 : ℝ)^21
          rw [show |(11952143/20000000 : ℝ)|=(11952143/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11952143 20000000 4676781833559 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(8154833/12500000 : ℝ)|^31≤(2661608278083/5000000000000 : ℝ)^21
          rw [show |(8154833/12500000 : ℝ)|=(8154833/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8154833 12500000 2661608278083 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(0 : ℝ)|^31≤(1/10000000000000 : ℝ)^21
          rw [show |(0 : ℝ)|=(0 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 0 1 1 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (7094811089297348067/2000000000000000000 : ℝ) := by
    linear_combination (3963159/25000000 : ℝ)*h34+(4419577/25000000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(34899649/50000000 : ℝ)*h60+(14762643/20000000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(7174033/50000000 : ℝ)*h88+(4460359/25000000 : ℝ)*h94+(26108509/50000000 : ℝ)*h99+(11098787/100000000 : ℝ)*h106+(47487967/50000000 : ℝ)*h111+(31507689/25000000 : ℝ)*h114+(3384033/10000000 : ℝ)*h115+(67049743/50000000 : ℝ)*h116+(1937981/3125000 : ℝ)*h117+(2364937/2000000 : ℝ)*f.sum+(34697636693/10000000000000000000 : ℝ)*((hB.1 0 0).1)+(6135383/10000000000000000 : ℝ)*((hB.1 0 1).2)+(13508229089/4000000000000000000 : ℝ)*((hB.1 0 2).1)+(4892577307/10000000000000000000 : ℝ)*((hB.1 1 0).2)+(1582251/1000000000000000 : ℝ)*((hB.1 1 1).1)+(14802735889/4000000000000000000 : ℝ)*((hB.1 1 2).1)+(31071/250000000000000 : ℝ)*((hB.1 2 0).1)+(10414077/10000000000000000 : ℝ)*((hB.1 2 1).1)+(4846477/10000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

end HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0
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
    Lower300Adverse p ((![293,294,295,296,298,300,301,302,305,306,308,309] : Fin 12 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (293 : Fin 409)).1 (representativePattern (293 : Fin 409)).2 at fixed
    have pattern : representativePattern (293 : Fin 409) = (![![0,1,2],![0,2,1],![2,0,1]], ![![true,true,true],![false,true,false],![false,true,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall293WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (294 : Fin 409)).1 (representativePattern (294 : Fin 409)).2 at fixed
    have pattern : representativePattern (294 : Fin 409) = (![![0,1,2],![0,2,1],![2,0,1]], ![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall294WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (295 : Fin 409)).1 (representativePattern (295 : Fin 409)).2 at fixed
    have pattern : representativePattern (295 : Fin 409) = (![![0,1,2],![0,2,1],![2,0,1]], ![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall295WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (296 : Fin 409)).1 (representativePattern (296 : Fin 409)).2 at fixed
    have pattern : representativePattern (296 : Fin 409) = (![![0,1,2],![0,2,1],![2,0,1]], ![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall296WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (298 : Fin 409)).1 (representativePattern (298 : Fin 409)).2 at fixed
    have pattern : representativePattern (298 : Fin 409) = (![![0,1,2],![0,2,1],![2,0,1]], ![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall298WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (300 : Fin 409)).1 (representativePattern (300 : Fin 409)).2 at fixed
    have pattern : representativePattern (300 : Fin 409) = (![![0,1,2],![0,2,1],![2,1,0]], ![![true,true,true],![false,true,false],![false,true,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall300WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (301 : Fin 409)).1 (representativePattern (301 : Fin 409)).2 at fixed
    have pattern : representativePattern (301 : Fin 409) = (![![0,1,2],![0,2,1],![2,1,0]], ![![true,true,true],![false,true,false],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall301WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (302 : Fin 409)).1 (representativePattern (302 : Fin 409)).2 at fixed
    have pattern : representativePattern (302 : Fin 409) = (![![0,1,2],![0,2,1],![2,1,0]], ![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall302WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (305 : Fin 409)).1 (representativePattern (305 : Fin 409)).2 at fixed
    have pattern : representativePattern (305 : Fin 409) = (![![0,1,2],![0,2,1],![2,1,0]], ![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall305WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (306 : Fin 409)).1 (representativePattern (306 : Fin 409)).2 at fixed
    have pattern : representativePattern (306 : Fin 409) = (![![0,1,2],![0,2,1],![2,1,0]], ![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall306WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (308 : Fin 409)).1 (representativePattern (308 : Fin 409)).2 at fixed
    have pattern : representativePattern (308 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,false,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall308WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (309 : Fin 409)).1 (representativePattern (309 : Fin 409)).2 at fixed
    have pattern : representativePattern (309 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,false,false],![false,true,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup293_294_295_296_298_300_301_302_305_306_308_309Cell0.exclude300DoubleSmall309WideDirectCell0 p ha hb _ fixed

#print axioms solution
