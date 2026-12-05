-- Prove2me | solution 1 for Hlawka290.bridge_double_small_112_113_116_117_119_120_121_123_124_125_134_135
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:45:31.714188+00:00
-- url     : https://prove2.me/submissions/a512f3aa-da8d-4ffd-ac51-93384ac85342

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

namespace HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0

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

theorem exclude300DoubleSmall116WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,2,0]]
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
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h76 : (1 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h108 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (29380179/50000000 : ℝ)*(X 1 0)+(-29380179/50000000 : ℝ)*(X 1 1)+(19224159/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29380179/50000000 : ℝ),(-29380179/50000000 : ℝ),(19224159/100000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (33822788183891673/10000000000000000 : ℝ) := by
    linear_combination (3124623/6250000 : ℝ)*h34+(129256883/100000000 : ℝ)*h43+(3347971/10000000 : ℝ)*h47+(27331/25000 : ℝ)*h59+(3125377/6250000 : ℝ)*h60+(5310193/50000000 : ℝ)*h76+(16045641/100000000 : ℝ)*h80+(55911407/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(901941/800000 : ℝ)*h98+(4241363/50000000 : ℝ)*h108+(27331/25000 : ℝ)*h111+(152128271/100000000 : ℝ)*h114+(901941/800000 : ℝ)*f.sum+(3311523/2000000000000000 : ℝ)*((hB.1 0 0).1)+(7063951/5000000000000000 : ℝ)*((hB.1 0 1).1)+(2429713/10000000000000000 : ℝ)*((hB.1 0 2).2)+(17561367/10000000000000000 : ℝ)*((hB.1 1 0).2)+(12061721/2500000000000000 : ℝ)*((hB.1 1 1).1)+(528667/78125000000000 : ℝ)*((hB.1 1 2).1)+(7063951/2500000000000000 : ℝ)*((hB.1 2 1).1)+(3311523/1000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall117WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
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
  have h73 : (-1 : ℝ)*(X 1 1)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h106 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 1 0) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (-80226363/100000000 : ℝ)*(X 0 0)+(-26247021/100000000 : ℝ)*(X 0 1)+(-26247021/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-80226363/100000000 : ℝ),(-26247021/100000000 : ℝ),(-26247021/100000000 : ℝ)] ![(288944087307/400000000000 : ℝ),(347049533437/2500000000000 : ℝ),(347049533437/2500000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-80226363/100000000 : ℝ)|^31≤(288944087307/400000000000 : ℝ)^21
          rw [show |(-80226363/100000000 : ℝ)|=(80226363/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 80226363 100000000 288944087307 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26247021/100000000 : ℝ)|^31≤(347049533437/2500000000000 : ℝ)^21
          rw [show |(-26247021/100000000 : ℝ)|=(26247021/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26247021 100000000 347049533437 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26247021/100000000 : ℝ)|^31≤(347049533437/2500000000000 : ℝ)^21
          rw [show |(-26247021/100000000 : ℝ)|=(26247021/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26247021 100000000 347049533437 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (4751041/10000000 : ℝ)*(X 1 0)+(-4751041/10000000 : ℝ)*(X 1 1)+(-4751041/10000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(4751041/10000000 : ℝ),(-4751041/10000000 : ℝ),(-4751041/10000000 : ℝ)] ![(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ)] (X 1)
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (32754444762839541/10000000000000000 : ℝ) := by
    linear_combination (61106641/100000000 : ℝ)*h34+(2496899/20000000 : ℝ)*h54+(4034357/25000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(38893359/100000000 : ℝ)*h60+(8737047/12500000 : ℝ)*h68+(6579413/12500000 : ℝ)*h73+(36212833/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(109181479/100000000 : ℝ)*h98+(3679541/50000000 : ℝ)*h106+(27331/25000 : ℝ)*h111+(170288119/100000000 : ℝ)*h112+(12771579/50000000 : ℝ)*h113+(109181479/100000000 : ℝ)*f.sum+(33538209/5000000000000000 : ℝ)*((hB.1 0 0).1)+(21315597/10000000000000000 : ℝ)*((hB.1 0 1).2)+(4233873/1250000000000000 : ℝ)*((hB.1 0 2).1)+(5166479/2000000000000000 : ℝ)*((hB.1 1 0).1)+(2426561/5000000000000000 : ℝ)*((hB.1 1 1).1)+(39960297/10000000000000000 : ℝ)*((hB.1 1 2).2)+(7063951/2500000000000000 : ℝ)*((hB.1 2 1).1)+(3311523/1000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall119WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h76 : (1 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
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
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-569739/781250 : ℝ)*(X 0 0)+(3240671/100000000 : ℝ)*(X 0 1)+(50635313/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-569739/781250 : ℝ),(3240671/100000000 : ℝ),(50635313/100000000 : ℝ)] ![(6274707691293/10000000000000 : ℝ),(31650712517/5000000000000 : ℝ),(3661989289889/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-569739/781250 : ℝ)|^31≤(6274707691293/10000000000000 : ℝ)^21
          rw [show |(-569739/781250 : ℝ)|=(569739/781250 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 569739 781250 6274707691293 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3240671/100000000 : ℝ)|^31≤(31650712517/5000000000000 : ℝ)^21
          rw [show |(3240671/100000000 : ℝ)|=(3240671/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3240671 100000000 31650712517 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(50635313/100000000 : ℝ)|^31≤(3661989289889/10000000000000 : ℝ)^21
          rw [show |(50635313/100000000 : ℝ)|=(50635313/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 50635313 100000000 3661989289889 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-6891721/100000000 : ℝ)*(X 2 0)+(87610777/100000000 : ℝ)*(X 2 1)+(-28662921/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-6891721/100000000 : ℝ),(87610777/100000000 : ℝ),(-28662921/100000000 : ℝ)] ![(192819252869/10000000000000 : ℝ),(8226289247481/10000000000000 : ℝ),(39522246311/250000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-6891721/100000000 : ℝ)|^31≤(192819252869/10000000000000 : ℝ)^21
          rw [show |(-6891721/100000000 : ℝ)|=(6891721/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6891721 100000000 192819252869 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(87610777/100000000 : ℝ)|^31≤(8226289247481/10000000000000 : ℝ)^21
          rw [show |(87610777/100000000 : ℝ)|=(87610777/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 87610777 100000000 8226289247481 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-28662921/100000000 : ℝ)|^31≤(39522246311/250000000000 : ℝ)^21
          rw [show |(-28662921/100000000 : ℝ)|=(28662921/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 28662921 100000000 39522246311 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (2273517/100000000 : ℝ)*(X 0 0)+(9159749/100000000 : ℝ)*(X 0 1)+(48872901/50000000 : ℝ)*(X 0 2)+(2273517/100000000 : ℝ)*(X 1 0)+(9159749/100000000 : ℝ)*(X 1 1)+(48872901/50000000 : ℝ)*(X 1 2)+(2273517/100000000 : ℝ)*(X 2 0)+(9159749/100000000 : ℝ)*(X 2 1)+(48872901/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2273517/100000000 : ℝ),(9159749/100000000 : ℝ),(48872901/50000000 : ℝ)] ![(37512286971/10000000000000 : ℝ),(29345561071/1000000000000 : ℝ),(9669030511231/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2273517/100000000 : ℝ)|^31≤(37512286971/10000000000000 : ℝ)^21
          rw [show |(2273517/100000000 : ℝ)|=(2273517/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2273517 100000000 37512286971 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(9159749/100000000 : ℝ)|^31≤(29345561071/1000000000000 : ℝ)^21
          rw [show |(9159749/100000000 : ℝ)|=(9159749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9159749 100000000 29345561071 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(48872901/50000000 : ℝ)|^31≤(9669030511231/10000000000000 : ℝ)^21
          rw [show |(48872901/50000000 : ℝ)|=(48872901/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 48872901 50000000 9669030511231 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-11352801/12500000 : ℝ)*(X 0 0)+(-655951/50000000 : ℝ)*(X 0 1)+(12605203/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-11352801/12500000 : ℝ),(-655951/50000000 : ℝ),(12605203/50000000 : ℝ)] ![(173506168143/200000000000 : ℝ),(16659576719/10000000000000 : ℝ),(1308030463863/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-11352801/12500000 : ℝ)|^31≤(173506168143/200000000000 : ℝ)^21
          rw [show |(-11352801/12500000 : ℝ)|=(11352801/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11352801 12500000 173506168143 200000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-655951/50000000 : ℝ)|^31≤(16659576719/10000000000000 : ℝ)^21
          rw [show |(-655951/50000000 : ℝ)|=(655951/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 655951 50000000 16659576719 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(12605203/50000000 : ℝ)|^31≤(1308030463863/10000000000000 : ℝ)^21
          rw [show |(12605203/50000000 : ℝ)|=(12605203/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12605203 50000000 1308030463863 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (71574561/100000000 : ℝ)*(X 1 0)+(148407/12500000 : ℝ)*(X 1 1)+(26337779/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(71574561/100000000 : ℝ),(148407/12500000 : ℝ),(26337779/50000000 : ℝ)] ![(24414967873/40000000000 : ℝ),(575070027/400000000000 : ℝ),(1940939843547/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(71574561/100000000 : ℝ)|^31≤(24414967873/40000000000 : ℝ)^21
          rw [show |(71574561/100000000 : ℝ)|=(71574561/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 71574561 100000000 24414967873 40000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(148407/12500000 : ℝ)|^31≤(575070027/400000000000 : ℝ)^21
          rw [show |(148407/12500000 : ℝ)|=(148407/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 148407 12500000 575070027 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(26337779/50000000 : ℝ)|^31≤(1940939843547/5000000000000 : ℝ)^21
          rw [show |(26337779/50000000 : ℝ)|=(26337779/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26337779 50000000 1940939843547 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (12667713/50000000 : ℝ)*(X 2 0)+(51726713/100000000 : ℝ)*(X 2 1)+(-30853159/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(12667713/50000000 : ℝ),(51726713/100000000 : ℝ),(-30853159/50000000 : ℝ)] ![(263523445199/2000000000000 : ℝ),(1889551092051/5000000000000 : ℝ),(2451639474091/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(12667713/50000000 : ℝ)|^31≤(263523445199/2000000000000 : ℝ)^21
          rw [show |(12667713/50000000 : ℝ)|=(12667713/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12667713 50000000 263523445199 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(51726713/100000000 : ℝ)|^31≤(1889551092051/5000000000000 : ℝ)^21
          rw [show |(51726713/100000000 : ℝ)|=(51726713/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51726713 100000000 1889551092051 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-30853159/50000000 : ℝ)|^31≤(2451639474091/5000000000000 : ℝ)^21
          rw [show |(-30853159/50000000 : ℝ)|=(30853159/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30853159 50000000 2451639474091 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (436713561142836321/125000000000000000 : ℝ) := by
    linear_combination (25059341/50000000 : ℝ)*h34+(1118713/6250000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(291589/12500000 : ℝ)*h76+(18003059/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(211121/3125000 : ℝ)*h88+(22308793/100000000 : ℝ)*h106+(1602627/1562500 : ℝ)*h111+(40020297/50000000 : ℝ)*h113+(89284041/100000000 : ℝ)*h115+(21562723/50000000 : ℝ)*h116+(17307007/20000000 : ℝ)*h117+(22824847/20000000 : ℝ)*h118+(10208517/50000000 : ℝ)*h119+(116456947/100000000 : ℝ)*f.sum+(685866959/625000000000000000 : ℝ)*((hB.1 0 0).2)+(291061891/125000000000000000 : ℝ)*((hB.1 0 1).1)+(15209791/10000000000000000 : ℝ)*((hB.1 0 2).2)+(718986457/1250000000000000000 : ℝ)*((hB.1 1 0).1)+(746526341/125000000000000000 : ℝ)*((hB.1 1 1).1)+(50731793/10000000000000000 : ℝ)*((hB.1 1 2).2)+(2332899/2000000000000000 : ℝ)*((hB.1 2 0).2)+(52867957/10000000000000000 : ℝ)*((hB.1 2 1).1)+(33602111/10000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall120WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,true,false]]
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
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h80 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(-14586281633/80000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-29380179/50000000 : ℝ)*(X 0 0)+(19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-29380179/50000000 : ℝ),(19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (29380179/50000000 : ℝ)*(X 1 0)+(-19224159/100000000 : ℝ)*(X 1 1)+(-29380179/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29380179/50000000 : ℝ),(-19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 1)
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
  have h118 : (2983607/5000000 : ℝ)*(X 1 0)+(28617743/100000000 : ℝ)*(X 1 1)+(-51514453/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2983607/5000000 : ℝ),(28617743/100000000 : ℝ),(-51514453/100000000 : ℝ)] ![(4666552871707/10000000000000 : ℝ),(1577212904279/10000000000000 : ℝ),(1878116267921/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2983607/5000000 : ℝ)|^31≤(4666552871707/10000000000000 : ℝ)^21
          rw [show |(2983607/5000000 : ℝ)|=(2983607/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2983607 5000000 4666552871707 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(28617743/100000000 : ℝ)|^31≤(1577212904279/10000000000000 : ℝ)^21
          rw [show |(28617743/100000000 : ℝ)|=(28617743/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 28617743 100000000 1577212904279 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-51514453/100000000 : ℝ)|^31≤(1878116267921/5000000000000 : ℝ)^21
          rw [show |(-51514453/100000000 : ℝ)|=(51514453/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51514453 100000000 1878116267921 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (2026581/10000000 : ℝ)*(X 2 0)+(12772409/25000000 : ℝ)*(X 2 1)+(65392399/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2026581/10000000 : ℝ),(12772409/25000000 : ℝ),(65392399/100000000 : ℝ)] ![(118457232709/1250000000000 : ℝ),(3710595979147/10000000000000 : ℝ),(534174452147/1000000000000 : ℝ)] (X 2)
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
        · change |(65392399/100000000 : ℝ)|^31≤(534174452147/1000000000000 : ℝ)^21
          rw [show |(65392399/100000000 : ℝ)|=(65392399/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 65392399 100000000 534174452147 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (267206166672639/78125000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(21797189/25000000 : ℝ)*h43+(27786511/100000000 : ℝ)*h54+(2145903/20000000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(7435849/50000000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(26438973/100000000 : ℝ)*h102+(11984283/50000000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(25363841/20000000 : ℝ)*h113+(39664173/100000000 : ℝ)*h114+(4442299/25000000 : ℝ)*h115+(74343789/100000000 : ℝ)*h118+(4362487/6250000 : ℝ)*h119+(114007961/100000000 : ℝ)*f.sum+(300823/2500000000000000 : ℝ)*((hB.1 0 0).2)+(20628059/5000000000000000 : ℝ)*((hB.1 0 1).2)+(726601/2000000000000000 : ℝ)*((hB.1 0 2).2)+(5883877/2500000000000000 : ℝ)*((hB.1 1 0).2)+(23536993/10000000000000000 : ℝ)*((hB.1 1 1).2)+(23046983/5000000000000000 : ℝ)*((hB.1 1 2).2)+(6623661/2500000000000000 : ℝ)*((hB.1 2 0).2)+(3185921/2500000000000000 : ℝ)*((hB.1 2 1).1)+(33101027/5000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall121WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,false,false]]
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
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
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
  have h113 : (-29380179/50000000 : ℝ)*(X 0 0)+(19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-29380179/50000000 : ℝ),(19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (29380179/50000000 : ℝ)*(X 1 0)+(-19224159/100000000 : ℝ)*(X 1 1)+(-29380179/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29380179/50000000 : ℝ),(-19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 1)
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
  have h117 : (-2983607/5000000 : ℝ)*(X 0 0)+(-28617743/100000000 : ℝ)*(X 0 1)+(-51514453/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-2983607/5000000 : ℝ),(-28617743/100000000 : ℝ),(-51514453/100000000 : ℝ)] ![(4666552871707/10000000000000 : ℝ),(1577212904279/10000000000000 : ℝ),(1878116267921/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-2983607/5000000 : ℝ)|^31≤(4666552871707/10000000000000 : ℝ)^21
          rw [show |(-2983607/5000000 : ℝ)|=(2983607/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2983607 5000000 4666552871707 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-28617743/100000000 : ℝ)|^31≤(1577212904279/10000000000000 : ℝ)^21
          rw [show |(-28617743/100000000 : ℝ)|=(28617743/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 28617743 100000000 1577212904279 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-51514453/100000000 : ℝ)|^31≤(1878116267921/5000000000000 : ℝ)^21
          rw [show |(-51514453/100000000 : ℝ)|=(51514453/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51514453 100000000 1878116267921 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (2026581/10000000 : ℝ)*(X 2 0)+(12772409/25000000 : ℝ)*(X 2 1)+(65392399/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2026581/10000000 : ℝ),(12772409/25000000 : ℝ),(65392399/100000000 : ℝ)] ![(118457232709/1250000000000 : ℝ),(3710595979147/10000000000000 : ℝ),(534174452147/1000000000000 : ℝ)] (X 2)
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
        · change |(65392399/100000000 : ℝ)|^31≤(534174452147/1000000000000 : ℝ)^21
          rw [show |(65392399/100000000 : ℝ)|=(65392399/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 65392399 100000000 534174452147 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16878530185368717/5000000000000000 : ℝ) := by
    linear_combination (9231887/10000000 : ℝ)*h34+(39815439/100000000 : ℝ)*h43+(1043743/3125000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(768113/10000000 : ℝ)*h60+(498341/2000000 : ℝ)*h68+(27331/25000 : ℝ)*h85+(1155397/12500000 : ℝ)*h102+(3350121/12500000 : ℝ)*h106+(27331/25000 : ℝ)*h111+(30212793/50000000 : ℝ)*h113+(95287611/100000000 : ℝ)*h114+(26501161/50000000 : ℝ)*h115+(836811/800000 : ℝ)*h117+(50278033/100000000 : ℝ)*h119+(11252353/10000000 : ℝ)*f.sum+(2695981/1000000000000000 : ℝ)*((hB.1 0 0).1)+(18210533/5000000000000000 : ℝ)*((hB.1 0 1).1)+(774861/5000000000000000 : ℝ)*((hB.1 0 2).1)+(5299209/2500000000000000 : ℝ)*((hB.1 1 0).1)+(5761421/1250000000000000 : ℝ)*((hB.1 1 1).1)+(51882353/10000000000000000 : ℝ)*((hB.1 1 2).2)+(386367/2500000000000000 : ℝ)*((hB.1 2 0).2)+(12143267/2500000000000000 : ℝ)*((hB.1 2 1).1)+(22692787/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)+(1/100000000 : ℝ)*((hB.2.1 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall123WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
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
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(51984209979/200000000000 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (-284723/10000000 : ℝ)*(X 0 0)+(2425709/25000000 : ℝ)*(X 0 1)+(1949321/2000000 : ℝ)*(X 0 2)+(-284723/10000000 : ℝ)*(X 1 0)+(2425709/25000000 : ℝ)*(X 1 1)+(1949321/2000000 : ℝ)*(X 1 2)+(-284723/10000000 : ℝ)*(X 2 0)+(2425709/25000000 : ℝ)*(X 2 1)+(1949321/2000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-284723/10000000 : ℝ),(2425709/25000000 : ℝ),(1949321/2000000 : ℝ)] ![(817058807/156250000000 : ℝ),(79874748687/2500000000000 : ℝ),(9628207576549/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-284723/10000000 : ℝ)|^31≤(817058807/156250000000 : ℝ)^21
          rw [show |(-284723/10000000 : ℝ)|=(284723/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 284723 10000000 817058807 156250000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2425709/25000000 : ℝ)|^31≤(79874748687/2500000000000 : ℝ)^21
          rw [show |(2425709/25000000 : ℝ)|=(2425709/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2425709 25000000 79874748687 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1949321/2000000 : ℝ)|^31≤(9628207576549/10000000000000 : ℝ)^21
          rw [show |(1949321/2000000 : ℝ)|=(1949321/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1949321 2000000 9628207576549 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (62528269/100000000 : ℝ)*(X 1 0)+(62528269/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(62528269/100000000 : ℝ),(0 : ℝ),(62528269/100000000 : ℝ)] ![(2499999587991/5000000000000 : ℝ),(1/10000000000000 : ℝ),(2499999587991/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(62528269/100000000 : ℝ)|^31≤(2499999587991/5000000000000 : ℝ)^21
          rw [show |(62528269/100000000 : ℝ)|=(62528269/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62528269 100000000 2499999587991 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(0 : ℝ)|^31≤(1/10000000000000 : ℝ)^21
          rw [show |(0 : ℝ)|=(0 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 0 1 1 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(62528269/100000000 : ℝ)|^31≤(2499999587991/5000000000000 : ℝ)^21
          rw [show |(62528269/100000000 : ℝ)|=(62528269/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62528269 100000000 2499999587991 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-17396391/100000000 : ℝ)*(X 2 0)+(11856741/20000000 : ℝ)*(X 2 1)+(-11856741/20000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-17396391/100000000 : ℝ),(11856741/20000000 : ℝ),(-11856741/20000000 : ℝ)] ![(378218746069/5000000000000 : ℝ),(4621780413651/10000000000000 : ℝ),(4621780413651/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-17396391/100000000 : ℝ)|^31≤(378218746069/5000000000000 : ℝ)^21
          rw [show |(-17396391/100000000 : ℝ)|=(17396391/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 17396391 100000000 378218746069 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(11856741/20000000 : ℝ)|^31≤(4621780413651/10000000000000 : ℝ)^21
          rw [show |(11856741/20000000 : ℝ)|=(11856741/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11856741 20000000 4621780413651 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-11856741/20000000 : ℝ)|^31≤(4621780413651/10000000000000 : ℝ)^21
          rw [show |(-11856741/20000000 : ℝ)|=(11856741/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11856741 20000000 4621780413651 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (-44079377/50000000 : ℝ)*(X 0 0)+(30080349/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-44079377/50000000 : ℝ),(0 : ℝ),(30080349/100000000 : ℝ)] ![(1037794540901/1250000000000 : ℝ),(1/10000000000000 : ℝ),(848821061191/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-44079377/50000000 : ℝ)|^31≤(1037794540901/1250000000000 : ℝ)^21
          rw [show |(-44079377/50000000 : ℝ)|=(44079377/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 44079377 50000000 1037794540901 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(0 : ℝ)|^31≤(1/10000000000000 : ℝ)^21
          rw [show |(0 : ℝ)|=(0 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 0 1 1 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(30080349/100000000 : ℝ)|^31≤(848821061191/5000000000000 : ℝ)^21
          rw [show |(30080349/100000000 : ℝ)|=(30080349/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30080349 100000000 848821061191 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (44079377/50000000 : ℝ)*(X 1 0)+(30080349/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(44079377/50000000 : ℝ),(0 : ℝ),(30080349/100000000 : ℝ)] ![(1037794540901/1250000000000 : ℝ),(1/10000000000000 : ℝ),(848821061191/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(44079377/50000000 : ℝ)|^31≤(1037794540901/1250000000000 : ℝ)^21
          rw [show |(44079377/50000000 : ℝ)|=(44079377/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 44079377 50000000 1037794540901 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(0 : ℝ)|^31≤(1/10000000000000 : ℝ)^21
          rw [show |(0 : ℝ)|=(0 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 0 1 1 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(30080349/100000000 : ℝ)|^31≤(848821061191/5000000000000 : ℝ)^21
          rw [show |(30080349/100000000 : ℝ)|=(30080349/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30080349 100000000 848821061191 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (19939723/100000000 : ℝ)*(X 2 0)+(33975457/50000000 : ℝ)*(X 2 1)+(-24179733/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(19939723/100000000 : ℝ),(33975457/50000000 : ℝ),(-24179733/50000000 : ℝ)] ![(925234962823/10000000000000 : ℝ),(2826560648521/5000000000000 : ℝ),(684328434761/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(19939723/100000000 : ℝ)|^31≤(925234962823/10000000000000 : ℝ)^21
          rw [show |(19939723/100000000 : ℝ)|=(19939723/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19939723 100000000 925234962823 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(33975457/50000000 : ℝ)|^31≤(2826560648521/5000000000000 : ℝ)^21
          rw [show |(33975457/50000000 : ℝ)|=(33975457/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 33975457 50000000 2826560648521 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-24179733/50000000 : ℝ)|^31≤(684328434761/2000000000000 : ℝ)^21
          rw [show |(-24179733/50000000 : ℝ)|=(24179733/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 24179733 50000000 684328434761 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (17327269695963813/5000000000000000 : ℝ) := by
    linear_combination (22734681/100000000 : ℝ)*h34+(6327067/50000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(18643/6250000 : ℝ)*h60+(6327067/50000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(138527/5000000 : ℝ)*h98+(103723/2000000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(76967031/100000000 : ℝ)*h112+(5199829/25000000 : ℝ)*h114+(27171453/50000000 : ℝ)*h115+(27649961/20000000 : ℝ)*h116+(19002819/20000000 : ℝ)*h117+(29200839/50000000 : ℝ)*h118+(28878781/25000000 : ℝ)*f.sum+(14531897/2000000000000000 : ℝ)*((hB.1 0 0).2)+(19799979/2500000000000000 : ℝ)*((hB.1 0 1).1)+(1029453/250000000000000 : ℝ)*((hB.1 0 2).2)+(69614881/10000000000000000 : ℝ)*((hB.1 1 0).2)+(19799979/2500000000000000 : ℝ)*((hB.1 1 1).1)+(30688453/5000000000000000 : ℝ)*((hB.1 1 2).2)+(764409/5000000000000000 : ℝ)*((hB.1 2 0).1)+(57418071/5000000000000000 : ℝ)*((hB.1 2 1).1)+(55524179/5000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall124WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h48 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have ht := (f.column 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h80 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-29380179/50000000 : ℝ)*(X 0 0)+(19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-29380179/50000000 : ℝ),(19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (29380179/50000000 : ℝ)*(X 1 0)+(-19224159/100000000 : ℝ)*(X 1 1)+(-29380179/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29380179/50000000 : ℝ),(-19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 1)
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
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h120 : (9/6250000 : ℝ)*(X 0 0)+(21255367/25000000 : ℝ)*(X 0 1)+(-17539249/50000000 : ℝ)*(X 0 2)+(9/6250000 : ℝ)*(X 1 0)+(21255367/25000000 : ℝ)*(X 1 1)+(-17539249/50000000 : ℝ)*(X 1 2)+(9/6250000 : ℝ)*(X 2 0)+(21255367/25000000 : ℝ)*(X 2 1)+(-17539249/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(9/6250000 : ℝ),(21255367/25000000 : ℝ),(-17539249/50000000 : ℝ)] ![(23803/10000000000000 : ℝ),(157398571/200000000 : ℝ),(2130069831501/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(9/6250000 : ℝ)|^31≤(23803/10000000000000 : ℝ)^21
          rw [show |(9/6250000 : ℝ)|=(9/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9 6250000 23803 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(21255367/25000000 : ℝ)|^31≤(157398571/200000000 : ℝ)^21
          rw [show |(21255367/25000000 : ℝ)|=(21255367/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21255367 25000000 157398571 200000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-17539249/50000000 : ℝ)|^31≤(2130069831501/10000000000000 : ℝ)^21
          rw [show |(-17539249/50000000 : ℝ)|=(17539249/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 17539249 50000000 2130069831501 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h121 : (-42459671/50000000 : ℝ)*(X 0 0)+(1368253/100000000 : ℝ)*(X 0 1)+(-17518181/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-42459671/50000000 : ℝ),(1368253/100000000 : ℝ),(-17518181/50000000 : ℝ)] ![(7855977828739/10000000000000 : ℝ),(17726647301/10000000000000 : ℝ),(2126293898277/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-42459671/50000000 : ℝ)|^31≤(7855977828739/10000000000000 : ℝ)^21
          rw [show |(-42459671/50000000 : ℝ)|=(42459671/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 42459671 50000000 7855977828739 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1368253/100000000 : ℝ)|^31≤(17726647301/10000000000000 : ℝ)^21
          rw [show |(1368253/100000000 : ℝ)|=(1368253/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1368253 100000000 17726647301 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-17518181/50000000 : ℝ)|^31≤(2126293898277/10000000000000 : ℝ)^21
          rw [show |(-17518181/50000000 : ℝ)|=(17518181/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 17518181 50000000 2126293898277 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h122 : (41246097/50000000 : ℝ)*(X 1 0)+(11977751/100000000 : ℝ)*(X 1 1)+(-425437/1250000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(41246097/50000000 : ℝ),(11977751/100000000 : ℝ),(-425437/1250000 : ℝ)] ![(940847997333/1250000000000 : ℝ),(436019955689/10000000000000 : ℝ),(1018597270711/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(41246097/50000000 : ℝ)|^31≤(940847997333/1250000000000 : ℝ)^21
          rw [show |(41246097/50000000 : ℝ)|=(41246097/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 41246097 50000000 940847997333 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(11977751/100000000 : ℝ)|^31≤(436019955689/10000000000000 : ℝ)^21
          rw [show |(11977751/100000000 : ℝ)|=(11977751/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11977751 100000000 436019955689 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-425437/1250000 : ℝ)|^31≤(1018597270711/5000000000000 : ℝ)^21
          rw [show |(-425437/1250000 : ℝ)|=(425437/1250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 425437 1250000 1018597270711 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h123 : (337/100000000 : ℝ)*(X 2 0)+(9798989/25000000 : ℝ)*(X 2 1)+(10278041/12500000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(337/100000000 : ℝ),(9798989/25000000 : ℝ),(10278041/12500000 : ℝ)] ![(83511/10000000000000 : ℝ),(2509265549487/10000000000000 : ℝ),(7490732714351/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(337/100000000 : ℝ)|^31≤(83511/10000000000000 : ℝ)^21
          rw [show |(337/100000000 : ℝ)|=(337/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 337 100000000 83511 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(9798989/25000000 : ℝ)|^31≤(2509265549487/10000000000000 : ℝ)^21
          rw [show |(9798989/25000000 : ℝ)|=(9798989/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9798989 25000000 2509265549487 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(10278041/12500000 : ℝ)|^31≤(7490732714351/10000000000000 : ℝ)^21
          rw [show |(10278041/12500000 : ℝ)|=(10278041/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10278041 12500000 7490732714351 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (13503032954970690243/4000000000000000000 : ℝ) := by
    linear_combination (51283467/100000000 : ℝ)*h34+(43047709/100000000 : ℝ)*h48+(22763723/50000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(17/20000000 : ℝ)*h61+(21078311/100000000 : ℝ)*h80+(21864783/20000000 : ℝ)*h85+(89656067/100000000 : ℝ)*h102+(27331/25000 : ℝ)*h111+(18824171/50000000 : ℝ)*h113+(14467721/100000000 : ℝ)*h114+(708603/12500000 : ℝ)*h120+(126160311/100000000 : ℝ)*h121+(1961151/2000000 : ℝ)*h122+(11434559/50000000 : ℝ)*h123+(22505037/20000000 : ℝ)*f.sum+(17793527/10000000000000000 : ℝ)*((hB.1 0 0).2)+(5039768443/4000000000000000000 : ℝ)*((hB.1 0 1).1)+(12538649839/1600000000000000000 : ℝ)*((hB.1 0 2).2)+(36037089/10000000000000000 : ℝ)*((hB.1 1 0).1)+(15267847/10000000000000000 : ℝ)*((hB.1 1 1).1)+(1051217/2000000000000000 : ℝ)*((hB.1 1 2).2)+(11601711/5000000000000000 : ℝ)*((hB.1 2 0).1)+(7514067243/4000000000000000000 : ℝ)*((hB.1 2 1).1)+(8826632719/1600000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall125WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,false,false]]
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
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h80 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(51984209979/200000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-29380179/50000000 : ℝ)*(X 0 0)+(19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-29380179/50000000 : ℝ),(19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (29380179/50000000 : ℝ)*(X 1 0)+(-19224159/100000000 : ℝ)*(X 1 1)+(-29380179/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29380179/50000000 : ℝ),(-19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 1)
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
  have h117 : (-12826323/25000000 : ℝ)*(X 0 0)+(-201257/500000 : ℝ)*(X 0 1)+(-50584937/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-12826323/25000000 : ℝ),(-201257/500000 : ℝ),(-50584937/100000000 : ℝ)] ![(933435158987/2500000000000 : ℝ),(65241129403/250000000000 : ℝ),(3656612454431/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-12826323/25000000 : ℝ)|^31≤(933435158987/2500000000000 : ℝ)^21
          rw [show |(-12826323/25000000 : ℝ)|=(12826323/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12826323 25000000 933435158987 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-201257/500000 : ℝ)|^31≤(65241129403/250000000000 : ℝ)^21
          rw [show |(-201257/500000 : ℝ)|=(201257/500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 201257 500000 65241129403 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-50584937/100000000 : ℝ)|^31≤(3656612454431/10000000000000 : ℝ)^21
          rw [show |(-50584937/100000000 : ℝ)|=(50584937/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 50584937 100000000 3656612454431 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (29257759/50000000 : ℝ)*(X 1 0)+(1708901/6250000 : ℝ)*(X 1 1)+(-53681291/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29257759/50000000 : ℝ),(1708901/6250000 : ℝ),(-53681291/100000000 : ℝ)] ![(906729492479/2000000000000 : ℝ),(1474565183543/10000000000000 : ℝ),(99794641697/250000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(29257759/50000000 : ℝ)|^31≤(906729492479/2000000000000 : ℝ)^21
          rw [show |(29257759/50000000 : ℝ)|=(29257759/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29257759 50000000 906729492479 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1708901/6250000 : ℝ)|^31≤(1474565183543/10000000000000 : ℝ)^21
          rw [show |(1708901/6250000 : ℝ)|=(1708901/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1708901 6250000 1474565183543 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-53681291/100000000 : ℝ)|^31≤(99794641697/250000000000 : ℝ)^21
          rw [show |(-53681291/100000000 : ℝ)|=(53681291/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 53681291 100000000 99794641697 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (10869883/50000000 : ℝ)*(X 2 0)+(25620517/50000000 : ℝ)*(X 2 1)+(16098971/25000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(10869883/50000000 : ℝ),(25620517/50000000 : ℝ),(16098971/25000000 : ℝ)] ![(525571671013/5000000000000 : ℝ),(1863419738507/5000000000000 : ℝ),(2611007779571/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(10869883/50000000 : ℝ)|^31≤(525571671013/5000000000000 : ℝ)^21
          rw [show |(10869883/50000000 : ℝ)|=(10869883/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10869883 50000000 525571671013 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(25620517/50000000 : ℝ)|^31≤(1863419738507/5000000000000 : ℝ)^21
          rw [show |(25620517/50000000 : ℝ)|=(25620517/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 25620517 50000000 1863419738507 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(16098971/25000000 : ℝ)|^31≤(2611007779571/5000000000000 : ℝ)^21
          rw [show |(16098971/25000000 : ℝ)|=(16098971/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 16098971 25000000 2611007779571 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (3406706238854487/1000000000000000 : ℝ) := by
    linear_combination (61166463/100000000 : ℝ)*h34+(70560329/100000000 : ℝ)*h43+(3041289/100000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(38833537/100000000 : ℝ)*h60+(6187419/20000000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(1066063/10000000 : ℝ)*h102+(27331/25000 : ℝ)*h111+(70494617/100000000 : ℝ)*h113+(17895763/20000000 : ℝ)*h114+(10921513/20000000 : ℝ)*h115+(33668387/100000000 : ℝ)*h117+(31455797/50000000 : ℝ)*h118+(12072169/25000000 : ℝ)*h119+(113556871/100000000 : ℝ)*f.sum+(2334429/400000000000000 : ℝ)*((hB.1 0 0).1)+(13360303/10000000000000000 : ℝ)*((hB.1 0 1).1)+(50509/31250000000000 : ℝ)*((hB.1 0 2).1)+(30489077/10000000000000000 : ℝ)*((hB.1 1 0).1)+(7679519/10000000000000000 : ℝ)*((hB.1 1 1).1)+(4161239/10000000000000000 : ℝ)*((hB.1 1 2).2)+(4526981/10000000000000000 : ℝ)*((hB.1 2 0).1)+(7052471/5000000000000000 : ℝ)*((hB.1 2 1).2)+(218791/156250000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).1)+(1/100000000 : ℝ)*((hB.2.1 1).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall134WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h1 : (-1 : ℝ)*(T) ≤ (-1 : ℝ) := by
    linarith only [f.Tone]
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
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h87 : (1 : ℝ)*(N 2)+(1 : ℝ)*(P 2) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 2]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (8432400096998127249/2500000000000000000 : ℝ) := by
    linear_combination (7781397/25000000 : ℝ)*h1+(213821/500000 : ℝ)*h34+(1307061/1000000 : ℝ)*h43+(19932883/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(879419/1000000 : ℝ)*h68+(19932883/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(2179081/6250000 : ℝ)*h87+(6527553/25000000 : ℝ)*h88+(12087123/12500000 : ℝ)*h98+(8815309/100000000 : ℝ)*h107+(12087123/25000000 : ℝ)*h111+(879419/1000000 : ℝ)*f.sum+(9925999583/5000000000000000000 : ℝ)*((hB.1 0 0).2)+(7063951/5000000000000000 : ℝ)*((hB.1 0 1).1)+(3100811141/2000000000000000000 : ℝ)*((hB.1 0 2).1)+(9925999583/5000000000000000000 : ℝ)*((hB.1 1 0).2)+(7063951/5000000000000000 : ℝ)*((hB.1 1 1).1)+(3522234859/2000000000000000000 : ℝ)*((hB.1 1 2).2)+(7063951/2500000000000000 : ℝ)*((hB.1 2 1).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall135WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h1 : (-1 : ℝ)*(T) ≤ (-1 : ℝ) := by
    linarith only [f.Tone]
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
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h87 : (1 : ℝ)*(N 2)+(1 : ℝ)*(P 2) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 2]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (8432400096998127249/2500000000000000000 : ℝ) := by
    linear_combination (7781397/25000000 : ℝ)*h1+(213821/500000 : ℝ)*h34+(1307061/1000000 : ℝ)*h43+(19932883/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(879419/1000000 : ℝ)*h68+(19932883/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(2179081/6250000 : ℝ)*h87+(6527553/25000000 : ℝ)*h88+(12087123/12500000 : ℝ)*h98+(8815309/100000000 : ℝ)*h107+(12087123/25000000 : ℝ)*h111+(879419/1000000 : ℝ)*f.sum+(9925999583/5000000000000000000 : ℝ)*((hB.1 0 0).2)+(7063951/5000000000000000 : ℝ)*((hB.1 0 1).1)+(3522234859/2000000000000000000 : ℝ)*((hB.1 0 2).1)+(9925999583/5000000000000000000 : ℝ)*((hB.1 1 0).2)+(7063951/5000000000000000 : ℝ)*((hB.1 1 1).1)+(3100811141/2000000000000000000 : ℝ)*((hB.1 1 2).2)+(7063951/2500000000000000 : ℝ)*((hB.1 2 1).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall113WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h1 : (-1 : ℝ)*(T) ≤ (-1 : ℝ) := by
    linarith only [f.Tone]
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
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h87 : (1 : ℝ)*(N 2)+(1 : ℝ)*(P 2) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 2]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16864800240508421613/5000000000000000000 : ℝ) := by
    linear_combination (7781397/25000000 : ℝ)*h1+(213821/500000 : ℝ)*h34+(1307061/1000000 : ℝ)*h43+(19932883/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(879419/1000000 : ℝ)*h68+(19932883/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(2179081/6250000 : ℝ)*h87+(6527553/25000000 : ℝ)*h88+(12087123/12500000 : ℝ)*h98+(8815309/100000000 : ℝ)*h107+(12087123/25000000 : ℝ)*h111+(879419/1000000 : ℝ)*f.sum+(9925999583/5000000000000000000 : ℝ)*((hB.1 0 0).2)+(7063951/5000000000000000 : ℝ)*((hB.1 0 1).1)+(3100811141/2000000000000000000 : ℝ)*((hB.1 0 2).2)+(9925999583/5000000000000000000 : ℝ)*((hB.1 1 0).2)+(7063951/5000000000000000 : ℝ)*((hB.1 1 1).1)+(3100811141/2000000000000000000 : ℝ)*((hB.1 1 2).2)+(7063951/2500000000000000 : ℝ)*((hB.1 2 1).1)+(3311523/1000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall112WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h1 : (-1 : ℝ)*(T) ≤ (-1 : ℝ) := by
    linarith only [f.Tone]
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
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h87 : (1 : ℝ)*(N 2)+(1 : ℝ)*(P 2) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 2]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16864800246829777383/5000000000000000000 : ℝ) := by
    linear_combination (7781397/25000000 : ℝ)*h1+(213821/500000 : ℝ)*h34+(1307061/1000000 : ℝ)*h43+(19932883/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(879419/1000000 : ℝ)*h68+(19932883/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(2179081/6250000 : ℝ)*h87+(6527553/25000000 : ℝ)*h88+(12087123/12500000 : ℝ)*h98+(8815309/100000000 : ℝ)*h107+(12087123/25000000 : ℝ)*h111+(879419/1000000 : ℝ)*f.sum+(9925999583/5000000000000000000 : ℝ)*((hB.1 0 0).2)+(7063951/5000000000000000 : ℝ)*((hB.1 0 1).1)+(3522234859/2000000000000000000 : ℝ)*((hB.1 0 2).2)+(9925999583/5000000000000000000 : ℝ)*((hB.1 1 0).2)+(7063951/5000000000000000 : ℝ)*((hB.1 1 1).1)+(3522234859/2000000000000000000 : ℝ)*((hB.1 1 2).2)+(7063951/2500000000000000 : ℝ)*((hB.1 2 1).1)+(3311523/1000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

end HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0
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
    Lower300Adverse p ((![112,113,116,117,119,120,121,123,124,125,134,135] : Fin 12 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (112 : Fin 409)).1 (representativePattern (112 : Fin 409)).2 at fixed
    have pattern : representativePattern (112 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall112WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (113 : Fin 409)).1 (representativePattern (113 : Fin 409)).2 at fixed
    have pattern : representativePattern (113 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall113WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (116 : Fin 409)).1 (representativePattern (116 : Fin 409)).2 at fixed
    have pattern : representativePattern (116 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall116WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (117 : Fin 409)).1 (representativePattern (117 : Fin 409)).2 at fixed
    have pattern : representativePattern (117 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall117WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (119 : Fin 409)).1 (representativePattern (119 : Fin 409)).2 at fixed
    have pattern : representativePattern (119 : Fin 409) = (![![0,1,2],![0,1,2],![2,0,1]], ![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall119WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (120 : Fin 409)).1 (representativePattern (120 : Fin 409)).2 at fixed
    have pattern : representativePattern (120 : Fin 409) = (![![0,1,2],![0,1,2],![2,0,1]], ![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall120WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (121 : Fin 409)).1 (representativePattern (121 : Fin 409)).2 at fixed
    have pattern : representativePattern (121 : Fin 409) = (![![0,1,2],![0,1,2],![2,0,1]], ![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall121WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (123 : Fin 409)).1 (representativePattern (123 : Fin 409)).2 at fixed
    have pattern : representativePattern (123 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall123WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (124 : Fin 409)).1 (representativePattern (124 : Fin 409)).2 at fixed
    have pattern : representativePattern (124 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall124WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (125 : Fin 409)).1 (representativePattern (125 : Fin 409)).2 at fixed
    have pattern : representativePattern (125 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall125WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (134 : Fin 409)).1 (representativePattern (134 : Fin 409)).2 at fixed
    have pattern : representativePattern (134 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall134WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (135 : Fin 409)).1 (representativePattern (135 : Fin 409)).2 at fixed
    have pattern : representativePattern (135 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup112_113_116_117_119_120_121_123_124_125_134_135Cell0.exclude300DoubleSmall135WideDirectCell0 p ha hb _ fixed

#print axioms solution
