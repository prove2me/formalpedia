-- Prove2me | solution 1 for Hlawka290.bridge_double_small_188_189_191_192_193_263_264_265_266_269_270_271
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:57:34.730343+00:00
-- url     : https://prove2.me/submissions/441e8df5-030d-4130-a873-edbe7364cf53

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

namespace HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0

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

theorem exclude300DoubleSmall188WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,false,false]]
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
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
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
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (14235776891021238987/4000000000000000000 : ℝ) := by
    linear_combination (64087103/100000000 : ℝ)*h34+(76923703/100000000 : ℝ)*h54+(10239299/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(2641237/20000000 : ℝ)*h60+(16479707/12500000 : ℝ)*h68+(19739827/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(22706713/100000000 : ℝ)*h88+(593783/6250000 : ℝ)*h99+(86424231/100000000 : ℝ)*h102+(11431053/50000000 : ℝ)*h106+(86617287/100000000 : ℝ)*h111+(91359287/50000000 : ℝ)*h113+(118631471/100000000 : ℝ)*f.sum+(34070013027/20000000000000000000 : ℝ)*((hB.1 0 0).1)+(1118203929/8000000000000000000 : ℝ)*((hB.1 0 1).2)+(1951909/400000000000000 : ℝ)*((hB.1 0 2).2)+(35219306973/20000000000000000000 : ℝ)*((hB.1 1 0).2)+(6229288729/8000000000000000000 : ℝ)*((hB.1 1 1).2)+(3311523/2000000000000000 : ℝ)*((hB.1 1 2).2)+(1/100000000 : ℝ)*((hB.2.1 2).2)+(1/100000000 : ℝ)*(hB.2.2.2.2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall189WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,true,false]]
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
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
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
  have h114 : (6190619/10000000 : ℝ)*(X 1 0)+(6190619/10000000 : ℝ)*(X 1 1)+(-5721783/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(6190619/10000000 : ℝ),(6190619/10000000 : ℝ),(-5721783/100000000 : ℝ)] ![(24633710389/50000000000 : ℝ),(24633710389/50000000000 : ℝ),(73257090321/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(6190619/10000000 : ℝ)|^31≤(24633710389/50000000000 : ℝ)^21
          rw [show |(6190619/10000000 : ℝ)|=(6190619/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6190619 10000000 24633710389 50000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6190619/10000000 : ℝ)|^31≤(24633710389/50000000000 : ℝ)^21
          rw [show |(6190619/10000000 : ℝ)|=(6190619/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6190619 10000000 24633710389 50000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5721783/100000000 : ℝ)|^31≤(73257090321/5000000000000 : ℝ)^21
          rw [show |(-5721783/100000000 : ℝ)|=(5721783/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5721783 100000000 73257090321 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (-2832669/4000000 : ℝ)*(X 0 0)+(-1663237/50000000 : ℝ)*(X 0 1)+(-53076959/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-2832669/4000000 : ℝ),(-1663237/50000000 : ℝ),(-53076959/100000000 : ℝ)] ![(3004290720249/5000000000000 : ℝ),(65791085799/10000000000000 : ℝ),(3925625851237/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-2832669/4000000 : ℝ)|^31≤(3004290720249/5000000000000 : ℝ)^21
          rw [show |(-2832669/4000000 : ℝ)|=(2832669/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2832669 4000000 3004290720249 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1663237/50000000 : ℝ)|^31≤(65791085799/10000000000000 : ℝ)^21
          rw [show |(-1663237/50000000 : ℝ)|=(1663237/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1663237 50000000 65791085799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-53076959/100000000 : ℝ)|^31≤(3925625851237/10000000000000 : ℝ)^21
          rw [show |(-53076959/100000000 : ℝ)|=(53076959/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 53076959 100000000 3925625851237 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (82119037/100000000 : ℝ)*(X 1 0)+(24602131/100000000 : ℝ)*(X 1 1)+(-24602131/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(82119037/100000000 : ℝ),(24602131/100000000 : ℝ),(-24602131/100000000 : ℝ)] ![(7476577216241/10000000000000 : ℝ),(315427641043/2500000000000 : ℝ),(315427641043/2500000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(82119037/100000000 : ℝ)|^31≤(7476577216241/10000000000000 : ℝ)^21
          rw [show |(82119037/100000000 : ℝ)|=(82119037/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 82119037 100000000 7476577216241 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(24602131/100000000 : ℝ)|^31≤(315427641043/2500000000000 : ℝ)^21
          rw [show |(24602131/100000000 : ℝ)|=(24602131/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 24602131 100000000 315427641043 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-24602131/100000000 : ℝ)|^31≤(315427641043/2500000000000 : ℝ)^21
          rw [show |(-24602131/100000000 : ℝ)|=(24602131/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 24602131 100000000 315427641043 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (261259773128541/78125000000000 : ℝ) := by
    linear_combination (49849883/50000000 : ℝ)*h34+(2249411/3125000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(4898681/25000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(150117/50000000 : ℝ)*h88+(4898681/25000000 : ℝ)*h99+(22893969/25000000 : ℝ)*h102+(122519/25000000 : ℝ)*h107+(54511883/50000000 : ℝ)*h111+(12220353/25000000 : ℝ)*h113+(13657679/25000000 : ℝ)*h114+(162289189/100000000 : ℝ)*h116+(28420059/50000000 : ℝ)*h117+(55735417/50000000 : ℝ)*f.sum+(21162264543/10000000000000000000 : ℝ)*((hB.1 0 0).2)+(709708139/4000000000000000000 : ℝ)*((hB.1 0 1).2)+(9909389/2500000000000000 : ℝ)*((hB.1 0 2).2)+(9881086457/10000000000000000000 : ℝ)*((hB.1 1 0).1)+(13317415061/4000000000000000000 : ℝ)*((hB.1 1 1).1)+(47735701/10000000000000000 : ℝ)*((hB.1 1 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall191WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,true,false]]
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
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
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
  have h114 : (6190619/10000000 : ℝ)*(X 1 0)+(6190619/10000000 : ℝ)*(X 1 1)+(-5721783/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(6190619/10000000 : ℝ),(6190619/10000000 : ℝ),(-5721783/100000000 : ℝ)] ![(24633710389/50000000000 : ℝ),(24633710389/50000000000 : ℝ),(73257090321/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(6190619/10000000 : ℝ)|^31≤(24633710389/50000000000 : ℝ)^21
          rw [show |(6190619/10000000 : ℝ)|=(6190619/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6190619 10000000 24633710389 50000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6190619/10000000 : ℝ)|^31≤(24633710389/50000000000 : ℝ)^21
          rw [show |(6190619/10000000 : ℝ)|=(6190619/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6190619 10000000 24633710389 50000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5721783/100000000 : ℝ)|^31≤(73257090321/5000000000000 : ℝ)^21
          rw [show |(-5721783/100000000 : ℝ)|=(5721783/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5721783 100000000 73257090321 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (-68933251/100000000 : ℝ)*(X 0 0)+(-2433869/100000000 : ℝ)*(X 0 1)+(-11084413/20000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-68933251/100000000 : ℝ),(-2433869/100000000 : ℝ),(-11084413/20000000 : ℝ)] ![(1443544194323/2500000000000 : ℝ),(2074136329/500000000000 : ℝ),(209216943043/500000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-68933251/100000000 : ℝ)|^31≤(1443544194323/2500000000000 : ℝ)^21
          rw [show |(-68933251/100000000 : ℝ)|=(68933251/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 68933251 100000000 1443544194323 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-2433869/100000000 : ℝ)|^31≤(2074136329/500000000000 : ℝ)^21
          rw [show |(-2433869/100000000 : ℝ)|=(2433869/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2433869 100000000 2074136329 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-11084413/20000000 : ℝ)|^31≤(209216943043/500000000000 : ℝ)^21
          rw [show |(-11084413/20000000 : ℝ)|=(11084413/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11084413 20000000 209216943043 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (87103487/100000000 : ℝ)*(X 1 0)+(112241/400000 : ℝ)*(X 1 1)+(-1193131/12500000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(87103487/100000000 : ℝ),(112241/400000 : ℝ),(-1193131/12500000 : ℝ)] ![(2039017935783/2500000000000 : ℝ),(1532067788641/10000000000000 : ℝ),(155929460623/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(87103487/100000000 : ℝ)|^31≤(2039017935783/2500000000000 : ℝ)^21
          rw [show |(87103487/100000000 : ℝ)|=(87103487/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 87103487 100000000 2039017935783 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(112241/400000 : ℝ)|^31≤(1532067788641/10000000000000 : ℝ)^21
          rw [show |(112241/400000 : ℝ)|=(112241/400000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 112241 400000 1532067788641 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1193131/12500000 : ℝ)|^31≤(155929460623/5000000000000 : ℝ)^21
          rw [show |(-1193131/12500000 : ℝ)|=(1193131/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1193131 12500000 155929460623 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (216504144241454349/62500000000000000 : ℝ) := by
    linear_combination (37932687/100000000 : ℝ)*h34+(47403243/100000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(33432977/100000000 : ℝ)*h60+(308057/1562500 : ℝ)*h81+(27331/25000 : ℝ)*h85+(894823/3125000 : ℝ)*h88+(308057/1562500 : ℝ)*h99+(67118891/100000000 : ℝ)*h102+(315194/390625 : ℝ)*h111+(25983273/50000000 : ℝ)*h113+(22473357/100000000 : ℝ)*h114+(12679377/12500000 : ℝ)*h116+(25285699/20000000 : ℝ)*h117+(923751/800000 : ℝ)*f.sum+(186444079/62500000000000000 : ℝ)*((hB.1 0 0).2)+(1244740967/625000000000000000 : ℝ)*((hB.1 0 1).1)+(8042857/2000000000000000 : ℝ)*((hB.1 0 2).2)+(648207041/250000000000000000 : ℝ)*((hB.1 1 0).2)+(1182749783/625000000000000000 : ℝ)*((hB.1 1 1).2)+(29032047/5000000000000000 : ℝ)*((hB.1 1 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall192WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,true,false]]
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
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h89 : (-1 : ℝ)*(N 2)+(-1 : ℝ)*(P 2)+(1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Tpair 2]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h106 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 1 0) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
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
  have h114 : (6190619/10000000 : ℝ)*(X 1 0)+(6190619/10000000 : ℝ)*(X 1 1)+(-5721783/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(6190619/10000000 : ℝ),(6190619/10000000 : ℝ),(-5721783/100000000 : ℝ)] ![(24633710389/50000000000 : ℝ),(24633710389/50000000000 : ℝ),(73257090321/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(6190619/10000000 : ℝ)|^31≤(24633710389/50000000000 : ℝ)^21
          rw [show |(6190619/10000000 : ℝ)|=(6190619/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6190619 10000000 24633710389 50000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(6190619/10000000 : ℝ)|^31≤(24633710389/50000000000 : ℝ)^21
          rw [show |(6190619/10000000 : ℝ)|=(6190619/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6190619 10000000 24633710389 50000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5721783/100000000 : ℝ)|^31≤(73257090321/5000000000000 : ℝ)^21
          rw [show |(-5721783/100000000 : ℝ)|=(5721783/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5721783 100000000 73257090321 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (-3460183/5000000 : ℝ)*(X 0 0)+(-2550897/100000000 : ℝ)*(X 0 1)+(-55094593/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-3460183/5000000 : ℝ),(-2550897/100000000 : ℝ),(-55094593/100000000 : ℝ)] ![(2903822398537/5000000000000 : ℝ),(44460594687/10000000000000 : ℝ),(4147892961327/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-3460183/5000000 : ℝ)|^31≤(2903822398537/5000000000000 : ℝ)^21
          rw [show |(-3460183/5000000 : ℝ)|=(3460183/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3460183 5000000 2903822398537 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-2550897/100000000 : ℝ)|^31≤(44460594687/10000000000000 : ℝ)^21
          rw [show |(-2550897/100000000 : ℝ)|=(2550897/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2550897 100000000 44460594687 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-55094593/100000000 : ℝ)|^31≤(4147892961327/10000000000000 : ℝ)^21
          rw [show |(-55094593/100000000 : ℝ)|=(55094593/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 55094593 100000000 4147892961327 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (42698469/50000000 : ℝ)*(X 1 0)+(26600079/100000000 : ℝ)*(X 1 1)+(-994233/6250000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(42698469/50000000 : ℝ),(26600079/100000000 : ℝ),(-994233/6250000 : ℝ)] ![(247540233461/312500000000 : ℝ),(707925665369/5000000000000 : ℝ),(331429810687/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(42698469/50000000 : ℝ)|^31≤(247540233461/312500000000 : ℝ)^21
          rw [show |(42698469/50000000 : ℝ)|=(42698469/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 42698469 50000000 247540233461 312500000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(26600079/100000000 : ℝ)|^31≤(707925665369/5000000000000 : ℝ)^21
          rw [show |(26600079/100000000 : ℝ)|=(26600079/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26600079 100000000 707925665369 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-994233/6250000 : ℝ)|^31≤(331429810687/5000000000000 : ℝ)^21
          rw [show |(-994233/6250000 : ℝ)|=(994233/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 994233 6250000 331429810687 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (66627938358645183009/20000000000000000000 : ℝ) := by
    linear_combination (100789439/100000000 : ℝ)*h34+(80448829/100000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(7452073/50000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(789439/100000000 : ℝ)*h89+(7452073/50000000 : ℝ)*h99+(3814119/4000000 : ℝ)*h102+(6356217/50000000 : ℝ)*h106+(110113439/100000000 : ℝ)*h111+(20674681/100000000 : ℝ)*h113+(15576871/20000000 : ℝ)*h114+(191161319/100000000 : ℝ)*h116+(16581103/50000000 : ℝ)*h117+(111046561/100000000 : ℝ)*f.sum+(44093234113/8000000000000000000 : ℝ)*((hB.1 0 0).2)+(25093682219/20000000000000000000 : ℝ)*((hB.1 0 1).1)+(11009881/5000000000000000 : ℝ)*((hB.1 0 2).2)+(24461691713/8000000000000000000 : ℝ)*((hB.1 1 0).2)+(49913444219/20000000000000000000 : ℝ)*((hB.1 1 1).1)+(11972637/2500000000000000 : ℝ)*((hB.1 1 2).2)+(1/100000000 : ℝ)*((hB.2.1 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall193WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h51 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 2).1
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
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h109 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := signed_main_le_norm hp₁ X orders signs 2
    change _ ≤ P 2 at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(51984209979/200000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1406371179960307083/400000000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(916147/25000000 : ℝ)*h51+(109868417/100000000 : ℝ)*h54+(204773/1000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(58598797/50000000 : ℝ)*h68+(377217/1562500 : ℝ)*h81+(27331/25000 : ℝ)*h85+(916147/25000000 : ℝ)*h99+(22706601/20000000 : ℝ)*h102+(7764913/50000000 : ℝ)*h107+(761381/4000000 : ℝ)*h109+(5134341/4000000 : ℝ)*h111+(42706601/20000000 : ℝ)*h113+(58598797/50000000 : ℝ)*f.sum+(340484453/320000000000000000 : ℝ)*((hB.1 0 0).2)+(5769007321/800000000000000000 : ℝ)*((hB.1 0 1).2)+(20095113/2000000000000000 : ℝ)*((hB.1 0 2).1)+(174141147/320000000000000000 : ℝ)*((hB.1 1 0).1)+(2221979001/800000000000000000 : ℝ)*((hB.1 1 1).2)+(3311523/2000000000000000 : ℝ)*((hB.1 1 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).1)+(1/100000000 : ℝ)*((hB.2.1 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall263WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![true,false,true]]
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
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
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
  have h113 : (-26961539/50000000 : ℝ)*(X 0 0)+(-26961539/50000000 : ℝ)*(X 0 1)+(8298387/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 0)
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
        · change |(8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (26961539/50000000 : ℝ)*(X 1 0)+(-26961539/50000000 : ℝ)*(X 1 1)+(-8298387/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(-8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 1)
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
        · change |(-8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(-8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1006476588264104973/312500000000000000 : ℝ) := by
    linear_combination (45669513/100000000 : ℝ)*h34+(52134767/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(9532843/20000000 : ℝ)*h60+(28505943/25000000 : ℝ)*h68+(998561/25000000 : ℝ)*h80+(151451/4000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(208321/3125000 : ℝ)*h88+(25172807/25000000 : ℝ)*h98+(6211/5000000 : ℝ)*h107+(1604027/1562500 : ℝ)*h111+(153027013/100000000 : ℝ)*h113+(20498971/50000000 : ℝ)*h114+(42943/40000 : ℝ)*f.sum+(141596741/625000000000000000 : ℝ)*((hB.1 0 0).2)+(25336371/10000000000000000 : ℝ)*((hB.1 0 1).1)+(312967883/62500000000000000 : ℝ)*((hB.1 0 2).2)+(155109827/78125000000000000 : ℝ)*((hB.1 1 0).2)+(5088787/5000000000000000 : ℝ)*((hB.1 1 1).2)+(1556232043/250000000000000000 : ℝ)*((hB.1 1 2).1)+(2429713/10000000000000000 : ℝ)*((hB.1 2 1).2)+(2429713/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall264WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h1 : (-1 : ℝ)*(T) ≤ (-1 : ℝ) := by
    linarith only [f.Tone]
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
  have h82 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.2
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
  have h107 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-26961539/50000000 : ℝ)*(X 0 0)+(-26961539/50000000 : ℝ)*(X 0 1)+(8298387/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 0)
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
        · change |(8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (26961539/50000000 : ℝ)*(X 1 0)+(-26961539/50000000 : ℝ)*(X 1 1)+(-8298387/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(-8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 1)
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
        · change |(-8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(-8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-23014511/100000000 : ℝ)*(X 2 0)+(70345909/100000000 : ℝ)*(X 2 1)+(21651493/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-23014511/100000000 : ℝ),(70345909/100000000 : ℝ),(21651493/50000000 : ℝ)] ![(1143386504769/10000000000000 : ℝ),(5949705085499/10000000000000 : ℝ),(2906906773811/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-23014511/100000000 : ℝ)|^31≤(1143386504769/10000000000000 : ℝ)^21
          rw [show |(-23014511/100000000 : ℝ)|=(23014511/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 23014511 100000000 1143386504769 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(70345909/100000000 : ℝ)|^31≤(5949705085499/10000000000000 : ℝ)^21
          rw [show |(70345909/100000000 : ℝ)|=(70345909/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 70345909 100000000 5949705085499 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(21651493/50000000 : ℝ)|^31≤(2906906773811/10000000000000 : ℝ)^21
          rw [show |(21651493/50000000 : ℝ)|=(21651493/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21651493 50000000 2906906773811 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16270450580502173/5000000000000000 : ℝ) := by
    linear_combination (11745169/50000000 : ℝ)*h1+(13688921/100000000 : ℝ)*h47+(5869809/12500000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(38254831/50000000 : ℝ)*h60+(64924767/50000000 : ℝ)*h68+(20371263/100000000 : ℝ)*h80+(241193/50000000 : ℝ)*h82+(27331/25000 : ℝ)*h85+(11420377/10000000 : ℝ)*h98+(5211969/20000000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(102610857/100000000 : ℝ)*h113+(62959907/100000000 : ℝ)*h114+(2096009/100000000 : ℝ)*h115+(116299779/100000000 : ℝ)*f.sum+(3941243/1250000000000000 : ℝ)*((hB.1 0 0).2)+(37784539/10000000000000000 : ℝ)*((hB.1 0 1).1)+(62163847/10000000000000000 : ℝ)*((hB.1 0 2).2)+(614897/625000000000000 : ℝ)*((hB.1 1 0).2)+(15476461/2500000000000000 : ℝ)*((hB.1 1 1).2)+(1229991/2500000000000000 : ℝ)*((hB.1 1 2).1)+(22186599/10000000000000000 : ℝ)*((hB.1 2 0).2)+(11013133/2500000000000000 : ℝ)*((hB.1 2 1).2)+(45953161/10000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall265WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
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
  have h73 : (-1 : ℝ)*(X 1 1)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 1).1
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
  have h113 : (-26961539/50000000 : ℝ)*(X 0 0)+(-26961539/50000000 : ℝ)*(X 0 1)+(8298387/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 0)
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
        · change |(8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (26961539/50000000 : ℝ)*(X 1 0)+(-26961539/50000000 : ℝ)*(X 1 1)+(-8298387/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(-8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 1)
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
        · change |(-8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(-8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16140411499747701/5000000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(289583/500000 : ℝ)*h43+(50578507/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(30581737/50000000 : ℝ)*h68+(11477333/100000000 : ℝ)*h73+(10905757/100000000 : ℝ)*h80+(446003/20000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(107602741/100000000 : ℝ)*h98+(446183/50000000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(149686141/100000000 : ℝ)*h113+(6992387/20000000 : ℝ)*h114+(107602741/100000000 : ℝ)*f.sum+(292101/100000000000000 : ℝ)*((hB.1 0 0).1)+(26780387/10000000000000000 : ℝ)*((hB.1 0 1).1)+(757711/2000000000000000 : ℝ)*((hB.1 0 2).1)+(8477007/2500000000000000 : ℝ)*((hB.1 1 0).1)+(8477007/2500000000000000 : ℝ)*((hB.1 1 1).2)+(71061/1000000000000000 : ℝ)*((hB.1 1 2).2)+(2429713/10000000000000000 : ℝ)*((hB.1 2 1).2)+(2429713/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall266WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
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
  have h82 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.2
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
  have h107 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-26961539/50000000 : ℝ)*(X 0 0)+(-26961539/50000000 : ℝ)*(X 0 1)+(8298387/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 0)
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
        · change |(8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (26961539/50000000 : ℝ)*(X 1 0)+(-26961539/50000000 : ℝ)*(X 1 1)+(-8298387/25000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(26961539/50000000 : ℝ),(-26961539/50000000 : ℝ),(-8298387/25000000 : ℝ)] ![(502294406337/1250000000000 : ℝ),(502294406337/1250000000000 : ℝ),(1963287934921/10000000000000 : ℝ)] (X 1)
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
        · change |(-8298387/25000000 : ℝ)|^31≤(1963287934921/10000000000000 : ℝ)^21
          rw [show |(-8298387/25000000 : ℝ)|=(8298387/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 8298387 25000000 1963287934921 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-23014511/100000000 : ℝ)*(X 2 0)+(70345909/100000000 : ℝ)*(X 2 1)+(21651493/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-23014511/100000000 : ℝ),(70345909/100000000 : ℝ),(21651493/50000000 : ℝ)] ![(1143386504769/10000000000000 : ℝ),(5949705085499/10000000000000 : ℝ),(2906906773811/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-23014511/100000000 : ℝ)|^31≤(1143386504769/10000000000000 : ℝ)^21
          rw [show |(-23014511/100000000 : ℝ)|=(23014511/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 23014511 100000000 1143386504769 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(70345909/100000000 : ℝ)|^31≤(5949705085499/10000000000000 : ℝ)^21
          rw [show |(70345909/100000000 : ℝ)|=(70345909/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 70345909 100000000 5949705085499 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(21651493/50000000 : ℝ)|^31≤(2906906773811/10000000000000 : ℝ)^21
          rw [show |(21651493/50000000 : ℝ)|=(21651493/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21651493 50000000 2906906773811 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (4230664082475537/1250000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(131457897/100000000 : ℝ)*h43+(12017193/25000000 : ℝ)*h47+(17617211/50000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(14057813/50000000 : ℝ)*h68+(23370793/100000000 : ℝ)*h80+(910209/20000000 : ℝ)*h82+(27331/25000 : ℝ)*h85+(93043031/100000000 : ℝ)*h98+(1779699/25000000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(16645519/50000000 : ℝ)*h113+(84702081/100000000 : ℝ)*h114+(4943669/25000000 : ℝ)*h115+(112817707/100000000 : ℝ)*f.sum+(23548567/5000000000000000 : ℝ)*((hB.1 0 0).1)+(55332579/10000000000000000 : ℝ)*((hB.1 0 1).2)+(1491659/10000000000000000 : ℝ)*((hB.1 0 2).2)+(799677/1250000000000000 : ℝ)*((hB.1 1 0).1)+(799677/1250000000000000 : ℝ)*((hB.1 1 1).2)+(2156653/2500000000000000 : ℝ)*((hB.1 1 2).1)+(419141/2500000000000000 : ℝ)*((hB.1 2 0).1)+(44029229/10000000000000000 : ℝ)*((hB.1 2 1).2)+(15552823/10000000000000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall269WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![true,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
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
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(-51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h107 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h109 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := signed_main_le_norm hp₁ X orders signs 2
    change _ ≤ P 2 at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (-36441/100000000 : ℝ)*(X 0 0)+(99540671/100000000 : ℝ)*(X 0 1)+(3389717/100000000 : ℝ)*(X 0 2)+(-36441/100000000 : ℝ)*(X 1 0)+(99540671/100000000 : ℝ)*(X 1 1)+(3389717/100000000 : ℝ)*(X 1 2)+(-36441/100000000 : ℝ)*(X 2 0)+(99540671/100000000 : ℝ)*(X 2 1)+(3389717/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-36441/100000000 : ℝ),(99540671/100000000 : ℝ),(3389717/100000000 : ℝ)] ![(41997393/5000000000000 : ℝ),(4966134252561/5000000000000 : ℝ),(8455733439/1250000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-36441/100000000 : ℝ)|^31≤(41997393/5000000000000 : ℝ)^21
          rw [show |(-36441/100000000 : ℝ)|=(36441/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 36441 100000000 41997393 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(99540671/100000000 : ℝ)|^31≤(4966134252561/5000000000000 : ℝ)^21
          rw [show |(99540671/100000000 : ℝ)|=(99540671/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 99540671 100000000 4966134252561 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3389717/100000000 : ℝ)|^31≤(8455733439/1250000000000 : ℝ)^21
          rw [show |(3389717/100000000 : ℝ)|=(3389717/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3389717 100000000 8455733439 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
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
  have h117 : (-43956597/50000000 : ℝ)*(X 0 0)+(15010217/50000000 : ℝ)*(X 0 1)+(58461/2500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-43956597/50000000 : ℝ),(15010217/50000000 : ℝ),(58461/2500000 : ℝ)] ![(8268241145379/10000000000000 : ℝ),(338530574739/2000000000000 : ℝ),(39104292841/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-43956597/50000000 : ℝ)|^31≤(8268241145379/10000000000000 : ℝ)^21
          rw [show |(-43956597/50000000 : ℝ)|=(43956597/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 43956597 50000000 8268241145379 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(15010217/50000000 : ℝ)|^31≤(338530574739/2000000000000 : ℝ)^21
          rw [show |(15010217/50000000 : ℝ)|=(15010217/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15010217 50000000 338530574739 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(58461/2500000 : ℝ)|^31≤(39104292841/10000000000000 : ℝ)^21
          rw [show |(58461/2500000 : ℝ)|=(58461/2500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58461 2500000 39104292841 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (21967417/25000000 : ℝ)*(X 1 0)+(14668327/50000000 : ℝ)*(X 1 1)+(-279347/6250000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(21967417/25000000 : ℝ),(14668327/50000000 : ℝ),(-279347/6250000 : ℝ)] ![(8262198890657/10000000000000 : ℝ),(1636049986629/10000000000000 : ℝ),(9936481/976562500 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(21967417/25000000 : ℝ)|^31≤(8262198890657/10000000000000 : ℝ)^21
          rw [show |(21967417/25000000 : ℝ)|=(21967417/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21967417 25000000 8262198890657 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(14668327/50000000 : ℝ)|^31≤(1636049986629/10000000000000 : ℝ)^21
          rw [show |(14668327/50000000 : ℝ)|=(14668327/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 14668327 50000000 1636049986629 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-279347/6250000 : ℝ)|^31≤(9936481/976562500 : ℝ)^21
          rw [show |(-279347/6250000 : ℝ)|=(279347/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 279347 6250000 9936481 976562500 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (20792741/100000000 : ℝ)*(X 2 0)+(-28553493/100000000 : ℝ)*(X 2 1)+(10234331/12500000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(20792741/100000000 : ℝ),(-28553493/100000000 : ℝ),(10234331/12500000 : ℝ)] ![(492127707101/5000000000000 : ℝ),(785994241629/5000000000000 : ℝ),(7443754461533/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(20792741/100000000 : ℝ)|^31≤(492127707101/5000000000000 : ℝ)^21
          rw [show |(20792741/100000000 : ℝ)|=(20792741/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 20792741 100000000 492127707101 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-28553493/100000000 : ℝ)|^31≤(785994241629/5000000000000 : ℝ)^21
          rw [show |(-28553493/100000000 : ℝ)|=(28553493/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 28553493 100000000 785994241629 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(10234331/12500000 : ℝ)|^31≤(7443754461533/10000000000000 : ℝ)^21
          rw [show |(10234331/12500000 : ℝ)|=(10234331/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10234331 12500000 7443754461533 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h122 : (610567/800000 : ℝ)*(X 1 0)+(5856433/12500000 : ℝ)*(X 1 1)+(-842821/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(610567/800000 : ℝ),(5856433/12500000 : ℝ),(-842821/50000000 : ℝ)] ![(6710567008513/10000000000000 : ℝ),(653062384153/2000000000000 : ℝ),(24119477109/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(610567/800000 : ℝ)|^31≤(6710567008513/10000000000000 : ℝ)^21
          rw [show |(610567/800000 : ℝ)|=(610567/800000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 610567 800000 6710567008513 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(5856433/12500000 : ℝ)|^31≤(653062384153/2000000000000 : ℝ)^21
          rw [show |(5856433/12500000 : ℝ)|=(5856433/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5856433 12500000 653062384153 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-842821/50000000 : ℝ)|^31≤(24119477109/10000000000000 : ℝ)^21
          rw [show |(-842821/50000000 : ℝ)|=(842821/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 842821 50000000 24119477109 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h123 : (144251/100000000 : ℝ)*(X 2 0)+(-235799/781250 : ℝ)*(X 2 1)+(5505813/6250000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(144251/100000000 : ℝ),(-235799/781250 : ℝ),(5505813/6250000 : ℝ)] ![(640203843/10000000000000 : ℝ),(853070170399/5000000000000 : ℝ),(8293217919543/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(144251/100000000 : ℝ)|^31≤(640203843/10000000000000 : ℝ)^21
          rw [show |(144251/100000000 : ℝ)|=(144251/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 144251 100000000 640203843 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-235799/781250 : ℝ)|^31≤(853070170399/5000000000000 : ℝ)^21
          rw [show |(-235799/781250 : ℝ)|=(235799/781250 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 235799 781250 853070170399 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(5505813/6250000 : ℝ)|^31≤(8293217919543/10000000000000 : ℝ)^21
          rw [show |(5505813/6250000 : ℝ)|=(5505813/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5505813 6250000 8293217919543 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (14228676009673453611/4000000000000000000 : ℝ) := by
    linear_combination (6732651/25000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(5997823/20000000 : ℝ)*h60+(1198583/5000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(2062981/12500000 : ℝ)*h107+(1786619/20000000 : ℝ)*h109+(23651419/20000000 : ℝ)*h111+(14002177/20000000 : ℝ)*h112+(7373339/25000000 : ℝ)*h115+(59286149/50000000 : ℝ)*h117+(1108271/12500000 : ℝ)*h118+(461/100000 : ℝ)*h119+(27939049/20000000 : ℝ)*h122+(44308971/50000000 : ℝ)*h123+(59286149/50000000 : ℝ)*f.sum+(3155702747/1600000000000000000 : ℝ)*((hB.1 0 0).2)+(257/156250000000000 : ℝ)*((hB.1 0 1).2)+(13890337001/4000000000000000000 : ℝ)*((hB.1 0 2).1)+(1966676987/1600000000000000000 : ℝ)*((hB.1 1 0).2)+(29342289/10000000000000000 : ℝ)*((hB.1 1 1).1)+(11366471801/4000000000000000000 : ℝ)*((hB.1 1 2).1)+(1981789/10000000000000000 : ℝ)*((hB.1 2 0).1)+(8167381/5000000000000000 : ℝ)*((hB.1 2 1).2)+(16307257/2500000000000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall270WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![false,true,false]]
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
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-14586281633/80000000000 : ℝ)*(X 2 1)+(-51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h107 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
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
  have h117 : (-87900523/100000000 : ℝ)*(X 0 0)+(29491023/100000000 : ℝ)*(X 0 1)+(789741/20000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-87900523/100000000 : ℝ),(29491023/100000000 : ℝ),(789741/20000000 : ℝ)] ![(8266482017297/10000000000000 : ℝ),(1648774223589/10000000000000 : ℝ),(4237110443/500000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-87900523/100000000 : ℝ)|^31≤(8266482017297/10000000000000 : ℝ)^21
          rw [show |(-87900523/100000000 : ℝ)|=(87900523/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 87900523 100000000 8266482017297 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29491023/100000000 : ℝ)|^31≤(1648774223589/10000000000000 : ℝ)^21
          rw [show |(29491023/100000000 : ℝ)|=(29491023/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29491023 100000000 1648774223589 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(789741/20000000 : ℝ)|^31≤(4237110443/500000000000 : ℝ)^21
          rw [show |(789741/20000000 : ℝ)|=(789741/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 789741 20000000 4237110443 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h123 : (-46143/100000000 : ℝ)*(X 2 0)+(-30113197/100000000 : ℝ)*(X 2 1)+(88138207/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-46143/100000000 : ℝ),(-30113197/100000000 : ℝ),(88138207/100000000 : ℝ)] ![(119010367/10000000000000 : ℝ),(1700379454443/10000000000000 : ℝ),(8299500034943/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-46143/100000000 : ℝ)|^31≤(119010367/10000000000000 : ℝ)^21
          rw [show |(-46143/100000000 : ℝ)|=(46143/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 46143 100000000 119010367 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-30113197/100000000 : ℝ)|^31≤(1700379454443/10000000000000 : ℝ)^21
          rw [show |(-30113197/100000000 : ℝ)|=(30113197/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30113197 100000000 1700379454443 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(88138207/100000000 : ℝ)|^31≤(8299500034943/10000000000000 : ℝ)^21
          rw [show |(88138207/100000000 : ℝ)|=(88138207/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 88138207 100000000 8299500034943 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h124 : (-1/10000000 : ℝ)*(X 0 0)+(49933217/50000000 : ℝ)*(X 0 1)+(1470127/100000000 : ℝ)*(X 0 2)+(-1/10000000 : ℝ)*(X 1 0)+(49933217/50000000 : ℝ)*(X 1 1)+(1470127/100000000 : ℝ)*(X 1 2)+(-1/10000000 : ℝ)*(X 2 0)+(49933217/50000000 : ℝ)*(X 2 1)+(1470127/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-1/10000000 : ℝ),(49933217/50000000 : ℝ),(1470127/100000000 : ℝ)] ![(93/2000000000000 : ℝ),(9980289386001/10000000000000 : ℝ),(19709095277/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-1/10000000 : ℝ)|^31≤(93/2000000000000 : ℝ)^21
          rw [show |(-1/10000000 : ℝ)|=(1/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1 10000000 93 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(49933217/50000000 : ℝ)|^31≤(9980289386001/10000000000000 : ℝ)^21
          rw [show |(49933217/50000000 : ℝ)|=(49933217/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49933217 50000000 9980289386001 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1470127/100000000 : ℝ)|^31≤(19709095277/10000000000000 : ℝ)^21
          rw [show |(1470127/100000000 : ℝ)|=(1470127/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1470127 100000000 19709095277 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h125 : (-2876813/3125000 : ℝ)*(X 0 0)+(2283681/10000000 : ℝ)*(X 0 1)+(1460659/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-2876813/3125000 : ℝ),(2283681/10000000 : ℝ),(1460659/100000000 : ℝ)] ![(8850098254367/10000000000000 : ℝ),(45215124817/400000000000 : ℝ),(488050189/250000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-2876813/3125000 : ℝ)|^31≤(8850098254367/10000000000000 : ℝ)^21
          rw [show |(-2876813/3125000 : ℝ)|=(2876813/3125000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2876813 3125000 8850098254367 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2283681/10000000 : ℝ)|^31≤(45215124817/400000000000 : ℝ)^21
          rw [show |(2283681/10000000 : ℝ)|=(2283681/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2283681 10000000 45215124817 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1460659/100000000 : ℝ)|^31≤(488050189/250000000000 : ℝ)^21
          rw [show |(1460659/100000000 : ℝ)|=(1460659/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1460659 100000000 488050189 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h126 : (198743/250000 : ℝ)*(X 1 0)+(42252181/100000000 : ℝ)*(X 1 1)+(-3459897/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(198743/250000 : ℝ),(42252181/100000000 : ℝ),(-3459897/100000000 : ℝ)] ![(890861800583/1250000000000 : ℝ),(560676104169/2000000000000 : ℝ),(69723465593/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(198743/250000 : ℝ)|^31≤(890861800583/1250000000000 : ℝ)^21
          rw [show |(198743/250000 : ℝ)|=(198743/250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 198743 250000 890861800583 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(42252181/100000000 : ℝ)|^31≤(560676104169/2000000000000 : ℝ)^21
          rw [show |(42252181/100000000 : ℝ)|=(42252181/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 42252181 100000000 560676104169 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3459897/100000000 : ℝ)|^31≤(69723465593/10000000000000 : ℝ)^21
          rw [show |(-3459897/100000000 : ℝ)|=(3459897/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3459897 100000000 69723465593 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h127 : (7430391/100000000 : ℝ)*(X 2 0)+(-23337667/50000000 : ℝ)*(X 2 1)+(18745111/25000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(7430391/100000000 : ℝ),(-23337667/50000000 : ℝ),(18745111/25000000 : ℝ)] ![(21547563841/1000000000000 : ℝ),(129888294247/400000000000 : ℝ),(6537315423759/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(7430391/100000000 : ℝ)|^31≤(21547563841/1000000000000 : ℝ)^21
          rw [show |(7430391/100000000 : ℝ)|=(7430391/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7430391 100000000 21547563841 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-23337667/50000000 : ℝ)|^31≤(129888294247/400000000000 : ℝ)^21
          rw [show |(-23337667/50000000 : ℝ)|=(23337667/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 23337667 50000000 129888294247 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(18745111/25000000 : ℝ)|^31≤(6537315423759/10000000000000 : ℝ)^21
          rw [show |(18745111/25000000 : ℝ)|=(18745111/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 18745111 25000000 6537315423759 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (17765229964287501/5000000000000000 : ℝ) := by
    linear_combination (2800729/100000000 : ℝ)*h34+(22703827/100000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(16265331/100000000 : ℝ)*h60+(1033877/5000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(17691757/100000000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(64283/125000 : ℝ)*h115+(25233/2500000 : ℝ)*h117+(2478921/4000000 : ℝ)*h123+(4046697/5000000 : ℝ)*h124+(3757071/3125000 : ℝ)*h125+(134700193/100000000 : ℝ)*h126+(5035437/100000000 : ℝ)*h127+(59217431/50000000 : ℝ)*f.sum+(20052497/10000000000000000 : ℝ)*((hB.1 0 0).2)+(2832761/400000000000000 : ℝ)*((hB.1 0 1).1)+(9106443/2500000000000000 : ℝ)*((hB.1 0 2).2)+(1964437/2000000000000000 : ℝ)*((hB.1 1 0).2)+(5373759/2000000000000000 : ℝ)*((hB.1 1 1).1)+(26967629/5000000000000000 : ℝ)*((hB.1 1 2).2)+(741327/2500000000000000 : ℝ)*((hB.1 2 0).2)+(19803591/2500000000000000 : ℝ)*((hB.1 2 1).1)+(4275513/1000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall271WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,true],![true,false,true]]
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
  have h81 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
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
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (32916673077425019/10000000000000000 : ℝ) := by
    linear_combination (64344881/100000000 : ℝ)*h34+(305809/3125000 : ℝ)*h43+(5969451/100000000 : ℝ)*h47+(28778657/50000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(35655119/100000000 : ℝ)*h60+(20221859/20000000 : ℝ)*h68+(13025259/100000000 : ℝ)*h80+(4604411/50000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(109722243/100000000 : ℝ)*h98+(27331/25000 : ℝ)*h111+(31662357/20000000 : ℝ)*h113+(44268067/100000000 : ℝ)*h114+(109722243/100000000 : ℝ)*f.sum+(98833/2000000000000000 : ℝ)*((hB.1 0 0).2)+(98833/2000000000000000 : ℝ)*((hB.1 0 1).2)+(601241/2500000000000000 : ℝ)*((hB.1 0 2).1)+(16941721/10000000000000000 : ℝ)*((hB.1 1 0).1)+(17484451/10000000000000000 : ℝ)*((hB.1 1 1).2)+(16462781/10000000000000000 : ℝ)*((hB.1 1 2).2)+(2429713/10000000000000000 : ℝ)*((hB.1 2 1).2)+(2429713/10000000000000000 : ℝ)*((hB.1 2 2).2)
  linarith only [result,f.failure]

end HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0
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
    Lower300Adverse p ((![188,189,191,192,193,263,264,265,266,269,270,271] : Fin 12 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (188 : Fin 409)).1 (representativePattern (188 : Fin 409)).2 at fixed
    have pattern : representativePattern (188 : Fin 409) = (![![0,1,2],![0,1,2],![2,0,1]], ![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall188WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (189 : Fin 409)).1 (representativePattern (189 : Fin 409)).2 at fixed
    have pattern : representativePattern (189 : Fin 409) = (![![0,1,2],![0,1,2],![2,0,1]], ![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall189WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (191 : Fin 409)).1 (representativePattern (191 : Fin 409)).2 at fixed
    have pattern : representativePattern (191 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,false,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall191WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (192 : Fin 409)).1 (representativePattern (192 : Fin 409)).2 at fixed
    have pattern : representativePattern (192 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall192WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (193 : Fin 409)).1 (representativePattern (193 : Fin 409)).2 at fixed
    have pattern : representativePattern (193 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall193WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (263 : Fin 409)).1 (representativePattern (263 : Fin 409)).2 at fixed
    have pattern : representativePattern (263 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,true,true],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall263WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (264 : Fin 409)).1 (representativePattern (264 : Fin 409)).2 at fixed
    have pattern : representativePattern (264 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,true,true],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall264WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (265 : Fin 409)).1 (representativePattern (265 : Fin 409)).2 at fixed
    have pattern : representativePattern (265 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall265WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (266 : Fin 409)).1 (representativePattern (266 : Fin 409)).2 at fixed
    have pattern : representativePattern (266 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall266WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (269 : Fin 409)).1 (representativePattern (269 : Fin 409)).2 at fixed
    have pattern : representativePattern (269 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,true],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall269WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (270 : Fin 409)).1 (representativePattern (270 : Fin 409)).2 at fixed
    have pattern : representativePattern (270 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall270WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (271 : Fin 409)).1 (representativePattern (271 : Fin 409)).2 at fixed
    have pattern : representativePattern (271 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,true,true],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup188_189_191_192_193_263_264_265_266_269_270_271Cell0.exclude300DoubleSmall271WideDirectCell0 p ha hb _ fixed

#print axioms solution
