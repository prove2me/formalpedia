-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_0_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:40:56.110153+00:00
-- url     : https://prove2.me/submissions/40ddb362-a8ee-4727-bf37-8c24e9b0ae0c

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_40.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_box
import Theorems.hex_58.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s0
import Theorems.hex_86.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s1
import Theorems.hex_0c.hex_64.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s2
import Theorems.hex_f9.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s3
import Theorems.hex_6f.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s4
import Theorems.hex_5c.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s5
import Theorems.hex_da.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s6
import Theorems.hex_01.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s7
import Theorems.hex_4b.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s8
import Theorems.hex_ed.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s9
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order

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

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]



/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)


/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]




/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)












end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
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


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

private noncomputable def pairLength (q x y : ℝ) : ℝ := lpNorm q ![x,y]

private theorem pairLength_nonneg (q x y : ℝ) : 0≤pairLength q x y := lpNorm_nonneg q _

private theorem pairLength_power {q : ℝ} (hq : 0<q) (x y : ℝ) :
    (pairLength q x y)^q=|x|^q+|y|^q := by
  simpa [pairLength,Fin.sum_univ_two,Real.norm_eq_abs] using lpNorm_rpow hq (![x,y] : Fin 2 → ℝ)

private theorem root_power {q m : ℝ} (hq : 0<q) (hm : 0≤m) : (m^(1/q))^q=m := by
  rw [←Real.rpow_mul hm,one_div_mul_cancel hq.ne',Real.rpow_one]

private theorem pairLength_blend {q t : ℝ} (hq : 1≤q) (ht₀ : 0≤t) (ht₁ : t≤1)
    (x₀ x₁ y₀ y₁ : ℝ) :
    pairLength q ((1-t)*x₀+t*x₁) ((1-t)*y₀+t*y₁)≤
      (1-t)*pairLength q x₀ y₀+t*pairLength q x₁ y₁ := by
  have V : (1-t) • (![x₀,y₀] : Fin 2 → ℝ)+t • ![x₁,y₁]=
      ![(1-t)*x₀+t*x₁,(1-t)*y₀+t*y₁] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have H := (convexOn_lpNorm (ι := Fin 2) (E := ℝ) hq).2
    (Set.mem_univ ![x₀,y₀]) (Set.mem_univ ![x₁,y₁]) (sub_nonneg.mpr ht₁) ht₀ (by ring : 1-t+t=1)
  rw [V] at H
  exact H

private theorem pairLength_left_shift {q A c x y : ℝ} (hq : 1≤q) (hA₀ : 0≤A) (hA₁ : A≤1) :
    pairLength q (A*x) c≤pairLength q (A*y) c+|x-y| := by
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  have V : (![A*y,c] : Fin 2 → ℝ)+![A*(x-y),0]=![A*x,c] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  have H := lpNorm_add hq (![A*y,c] : Fin 2 → ℝ) ![A*(x-y),0]
  rw [V] at H
  have oneCoord : pairLength q (A*(x-y)) 0=|A*(x-y)| := by
    apply (Real.rpow_left_inj (pairLength_nonneg _ _ _) (abs_nonneg _) hq₀.ne').mp
    rw [pairLength_power hq₀,abs_zero,Real.zero_rpow hq₀.ne',add_zero]
  change pairLength q (A*x) c≤pairLength q (A*y) c+pairLength q (A*(x-y)) 0 at H
  rw [oneCoord,abs_mul,abs_of_nonneg hA₀] at H
  exact H.trans (add_le_add (le_refl _) (mul_le_of_le_one_left (abs_nonneg _) hA₁))

private theorem endpoint_same_sign_blend {l u z c t : ℝ}
    (hlz : l≤z) (hzu : z≤u) (hz : (1-t)*l+t*u=z)
    (hl : |l-c| < |l|) (hu : |u-c| < |u|) :
    (1-t)*|l|+t*|u|=|z| := by
  rcases le_or_gt 0 l with h | h
  · rw [abs_of_nonneg h,abs_of_nonneg (h.trans (hlz.trans hzu)),abs_of_nonneg (h.trans hlz)]
    exact hz
  · have hc : c<0 := by
      have H := (abs_lt.mp hl).1
      rw [abs_of_neg h] at H
      linarith only [H]
    have hu' : u<0 := by
      by_contra! ht
      have H := (abs_lt.mp hu).2
      rw [abs_of_nonneg ht] at H
      linarith only [hc,H]
    rw [abs_of_neg h,abs_of_neg hu',abs_of_neg (hzu.trans_lt hu')]
    linarith only [hz]

/-- The scalar directional error reaches its largest value at an endpoint. -/
theorem abs_power_minus_scaled_power_le_of_endpoints {q c n M l z u : ℝ}
    (hq : 1≤q) (hn : n≤1) (hlz : l≤z) (hzu : z≤u)
    (hl : |l-c|^q-n*|l|^q≤M) (hu : |u-c|^q-n*|u|^q≤M) :
    |z-c|^q-n*|z|^q≤M := by
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  rcases eq_or_lt_of_le (hlz.trans hzu) with he | he
  · have hz : z=l := le_antisymm (by simpa only [←he] using hzu) hlz
    simpa only [hz] using hl
  let t := (z-l)/(u-l)
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hlz) (sub_nonneg.mpr he.le)
  have ht₁ : t≤1 := (div_le_one (sub_pos.mpr he)).mpr (sub_le_sub_right hzu _)
  have hz : (1-t)*l+t*u=z := by dsimp [t]; field_simp [sub_ne_zero.mpr he.ne'] <;> ring
  have hzc : (1-t)*(l-c)+t*(u-c)=z-c := by linarith only [hz]
  rcases lt_or_ge n 0 with hn' | hn'
  · let A := (-n)^(1/q)
    let f (x : ℝ) := pairLength q (x-c) (A*x)
    have hA : 0≤A := Real.rpow_nonneg (neg_nonneg.mpr hn'.le) _
    have hPower (x : ℝ) : (f x)^q=|x-c|^q-n*|x|^q := by
      dsimp [f]
      rw [pairLength_power hq₀,abs_mul,abs_of_nonneg hA,Real.mul_rpow hA (abs_nonneg x),
        root_power hq₀ (neg_nonneg.mpr hn'.le)]
      ring
    have hM : 0≤M := by
      have H : 0≤(f l)^q := Real.rpow_nonneg (pairLength_nonneg q _ _) q
      rw [hPower] at H
      exact H.trans hl
    have bound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : f x≤M^(1/q) := by
      apply (Real.rpow_le_rpow_iff (pairLength_nonneg q _ _) (Real.rpow_nonneg hM _) hq₀).mp
      rw [hPower,root_power hq₀ hM]
      exact hx
    have blend := pairLength_blend hq ht₀ ht₁ (l-c) (u-c) (A*l) (A*u)
    rw [hzc,show (1-t)*(A*l)+t*(A*u)=A*z by rw [←hz]; ring] at blend
    have hz' : f z≤M^(1/q) := by
      have H := add_le_add (mul_le_mul_of_nonneg_left (bound l hl) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (bound u hu) ht₀)
      change f z≤(1-t)*f l+t*f u at blend
      linarith only [H,blend]
    have H := Real.rpow_le_rpow (pairLength_nonneg q _ _) hz' hq₀.le
    rwa [hPower,root_power hq₀ hM] at H
  let A := n^(1/q)
  have hA : 0≤A := Real.rpow_nonneg hn' _
  have hA₁ : A≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hn' hn (one_div_nonneg.mpr hq₀.le)
  have scale (x : ℝ) : (A*|x|)^q=n*|x|^q := by
    rw [Real.mul_rpow hA (abs_nonneg x),root_power hq₀ hn']
  rcases le_or_gt 0 M with hM | hM
  · let B := M^(1/q)
    let R (x : ℝ) := pairLength q (A*x) B
    have hB : 0≤B := Real.rpow_nonneg hM _
    have hPow (x : ℝ) : (R x)^q=n*|x|^q+M := by
      dsimp [R]
      rw [pairLength_power hq₀,abs_mul,abs_of_nonneg hA,abs_of_nonneg hB,scale,root_power hq₀ hM]
    have hBound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : |x-c|≤R x := by
      apply (Real.rpow_le_rpow_iff (abs_nonneg _) (pairLength_nonneg q _ _) hq₀).mp
      rw [hPow]
      linarith only [hx]
    have hlo := hBound l hl
    have hhi := hBound u hu
    have hZ : |z-c|≤R z := by
      rcases le_or_gt z c with h | h
      · have H := pairLength_left_shift (c:=B) (x:=l) (y:=z) hq hA hA₁
        change R l≤R z+|l-z| at H
        rw [abs_of_nonpos (sub_nonpos.mpr hlz)] at H
        rw [abs_of_nonpos (sub_nonpos.mpr (hlz.trans h))] at hlo
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [H,hlo]
      · have H := pairLength_left_shift (c:=B) (x:=u) (y:=z) hq hA hA₁
        change R u≤R z+|u-z| at H
        rw [abs_of_nonneg (sub_nonneg.mpr hzu)] at H
        rw [abs_of_nonneg (sub_nonneg.mpr (h.le.trans hzu))] at hhi
        rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
        linarith only [H,hhi]
    have H := Real.rpow_le_rpow (abs_nonneg _) hZ hq₀.le
    rw [hPow] at H
    linarith only [H]
  · let B := (-M)^(1/q)
    let f (x : ℝ) := pairLength q (x-c) B
    have hB : 0≤B := Real.rpow_nonneg (neg_nonneg.mpr hM.le) _
    have hPow (x : ℝ) : (f x)^q=|x-c|^q-M := by
      dsimp [f]
      rw [pairLength_power hq₀,abs_of_nonneg hB,root_power hq₀ (neg_nonneg.mpr hM.le)]
      ring
    have hStrict (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : |x-c| < |x| := by
      apply (Real.rpow_lt_rpow_iff (abs_nonneg _) (abs_nonneg _) hq₀).mp
      have H := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (abs_nonneg x) q)
      linarith only [hx,hM,H]
    have hSign := endpoint_same_sign_blend hlz hzu hz (hStrict l hl) (hStrict u hu)
    have hBound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : f x≤A*|x| := by
      apply (Real.rpow_le_rpow_iff (pairLength_nonneg _ _ _) (mul_nonneg hA (abs_nonneg _)) hq₀).mp
      rw [hPow,scale]
      linarith only [hx]
    have blend := pairLength_blend hq ht₀ ht₁ (l-c) (u-c) B B
    rw [hzc,show (1-t)*B+t*B=B by ring] at blend
    change f z≤(1-t)*f l+t*f u at blend
    have hz' : f z≤A*|z| := by
      have H := add_le_add (mul_le_mul_of_nonneg_left (hBound l hl) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (hBound u hu) ht₀)
      have eq : (1-t)*(A*|l|)+t*(A*|u|)=A*|z| := by rw [←hSign]; ring
      rw [eq] at H
      exact blend.trans H
    have H := Real.rpow_le_rpow (pairLength_nonneg _ _ _) hz' hq₀.le
    rw [hPow,scale] at H
    linarith only [H]


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem signedNormPower_mul (p a b : ℝ) :
    signedNormPower p (a*b)=signedNormPower p a*signedNormPower p b := by
  simp only [signedNormPower,abs_mul,Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]
  ring

theorem abs_signedNormPower {p : ℝ} (hp : 2<p) (x : ℝ) :
    |signedNormPower p x|=|x|^(p-1) := by
  by_cases hx : x=0
  · simp [signedNormPower,hx,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  unfold signedNormPower
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    _ = |x|^(p-2)*|x|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add (abs_pos.mpr hx)]; congr 1 <;> ring

theorem signedNormPower_of_nonneg {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    signedNormPower p x=x^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonneg : 0≤signedNormPower p x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx
  rwa [abs_of_nonneg nonneg,abs_of_nonneg hx] at H

theorem signedNormPower_of_nonpos {p x : ℝ} (hp : 2<p) (hx : x≤0) :
    signedNormPower p x= -(-x)^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonpos : signedNormPower p x≤0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hx
  rw [abs_of_nonpos nonpos,abs_of_nonpos hx] at H
  linarith only [H]

private theorem signedNormPower_abs_power {p q : ℝ} (hp : 2<p) (_hq : 0<q)
    (hConj : (p-1)*q=p) (x : ℝ) : |signedNormPower p x|^q=|x|^p := by
  rw [abs_signedNormPower hp,←Real.rpow_mul (abs_nonneg x),hConj]

theorem signedNormPower_mono {p : ℝ} (hp : 2≤p) : Monotone (signedNormPower p) := by
  intro x y hxy
  have ep : 0≤p-2 := sub_nonneg.mpr hp
  by_cases hx : 0≤x
  · have hy := hx.trans hxy
    simp only [signedNormPower,abs_of_nonneg hx,abs_of_nonneg hy]
    exact mul_le_mul (Real.rpow_le_rpow hx hxy ep) hxy hx (Real.rpow_nonneg hy _)
  by_cases hy : y≤0
  · have hx' : x≤0 := hxy.trans hy
    have H := mul_le_mul (Real.rpow_le_rpow (neg_nonneg.mpr hy) (neg_le_neg hxy) ep)
      (neg_le_neg hxy) (neg_nonneg.mpr hy) (Real.rpow_nonneg (neg_nonneg.mpr hx') (p-2))
    simp only [signedNormPower,abs_of_nonpos hx',abs_of_nonpos hy]
    linarith only [H]
  · have hx' := le_of_not_ge hx
    have hy' := le_of_not_ge hy
    unfold signedNormPower
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) _) hx').trans
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg y) _) hy')

def SmallRowMomentBound (p q k wy wz ww u v w : ℝ) : Prop :=
  |signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)|^q≤
    wy*|u|^p+wz*|v|^p+ww*|w|^p

private theorem SmallRowMomentBound.scale {p q k wy wz ww u v w : ℝ}
    (hp : 2<p) (hq : 0<q) (hConj : (p-1)*q=p)
    (h : SmallRowMomentBound p q k wy wz ww u v w) (t : ℝ) :
    SmallRowMomentBound p q k wy wz ww (t*u) (t*v) (t*w) := by
  unfold SmallRowMomentBound at h ⊢
  have factor : signedNormPower p (t*w)-k*(signedNormPower p (t*u)+signedNormPower p (t*v))=
      signedNormPower p t*(signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)) := by
    simp only [signedNormPower_mul]
    ring
  rw [factor,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),signedNormPower_abs_power hp hq hConj]
  simp only [abs_mul,Real.mul_rpow (abs_nonneg t) (abs_nonneg _)]
  have H := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg t) p)
  nlinarith only [H]

/-- Homogeneous scalar inequality recovered from the two signed unit-coordinate charts. -/
theorem small_row_moment_of_unit_rays {p q k wy wz ww a b : ℝ}
    (hp : 2<p) (hq : 0<q) (hConj : (p-1)*q=p)
    (first : ∀ t, |t|≤1 → SmallRowMomentBound p q k wy wz ww 1 t (a+b*t))
    (second : ∀ t, |t|≤1 → SmallRowMomentBound p q k wy wz ww t 1 (a*t+b))
    (u v : ℝ) : SmallRowMomentBound p q k wy wz ww u v (a*u+b*v) := by
  by_cases firstDom : |v|≤|u|
  · by_cases h0 : u=0
    · have h' : v=0 := abs_eq_zero.mp
        (le_antisymm (by simpa only [h0,abs_zero] using firstDom) (abs_nonneg _))
      subst u
      subst v
      simp [SmallRowMomentBound,signedNormPower,Real.zero_rpow hq.ne',
        Real.zero_rpow (by linarith only [hp] : p≠0)]
    let t := v/u
    have ht : |t|≤1 := by
      dsimp [t]
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr firstDom
    have hm : u*t=v := by dsimp [t]; field_simp [h0]
    have wEq : u*(a+b*t)=a*u+b*v := by rw [←hm]; ring
    simpa only [mul_one,hm,wEq] using (first t ht).scale hp hq hConj u
  · have hdom := le_of_not_ge firstDom
    have h0 : v≠0 := by
      intro hv
      rw [hv,abs_zero] at firstDom
      exact firstDom (abs_nonneg u)
    let t := u/v
    have ht : |t|≤1 := by
      dsimp [t]
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr hdom
    have hm : v*t=u := by dsimp [t]; field_simp [h0]
    have wEq : v*(a*t+b)=a*u+b*v := by rw [←hm]; ring
    simpa only [mul_one,hm,wEq] using (second t ht).scale hp hq hConj v

/-- Transfer the two extreme third-coordinate bounds to any intermediate value. -/
theorem small_row_moment_of_bracket {p q k wy wz ww u v w l r : ℝ}
    (hp : 2<p) (hq : 1≤q) (hConj : (p-1)*q=p) (hw : ww≤1)
    (hLo : l≤w) (hHi : w≤r)
    (hl : SmallRowMomentBound p q k wy wz ww u v l)
    (hr : SmallRowMomentBound p q k wy wz ww u v r) :
    SmallRowMomentBound p q k wy wz ww u v w := by
  let c := k*(signedNormPower p u+signedNormPower p v)
  let M := wy*|u|^p+wz*|v|^p
  have hq₀ := zero_lt_one.trans_le hq
  have endpoint (x : ℝ) (hx : SmallRowMomentBound p q k wy wz ww u v x) :
      |signedNormPower p x-c|^q-ww*|signedNormPower p x|^q≤M := by
    rw [signedNormPower_abs_power hp hq₀ hConj]
    unfold SmallRowMomentBound at hx
    dsimp only [c,M]
    linarith only [hx]
  have hm := signedNormPower_mono hp.le
  have H := abs_power_minus_scaled_power_le_of_endpoints hq hw (hm hLo) (hm hHi)
    (endpoint l hl) (endpoint r hr)
  rw [signedNormPower_abs_power hp hq₀ hConj] at H
  unfold SmallRowMomentBound
  dsimp only [c,M] at H
  linarith only [H]


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩


def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩


theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩






end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩



def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))


def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩





theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000


structure PowerRangeWitness where
  lower : PowerIntervalCertificate
  upper : PowerIntervalCertificate

def PowerRangeWitness.result (data : PowerRangeWitness) : RatInterval :=
  ⟨data.lower.values.lo,data.upper.values.hi⟩

def PowerRangeWitness.Valid (data : PowerRangeWitness) (base exponent : RatInterval) : Prop :=
  0≤base.lo ∧ data.lower.Valid base.lo exponent.lo exponent.hi ∧
    data.upper.Valid base.hi exponent.lo exponent.hi

instance (data : PowerRangeWitness) (base exponent : RatInterval) : Decidable (data.Valid base exponent) := by
  unfold PowerRangeWitness.Valid
  infer_instance

theorem PowerRangeWitness.sound {data : PowerRangeWitness} {base exponent : RatInterval} {x q : ℝ}
    (H : data.Valid base exponent) (hE : 0<exponent.lo) (hx : base.Contains x) (hq : exponent.Contains q) :
    data.result.Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq H.1 hE H.2.1 H.2.2




















end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩



end HlawkaSchatten.Threshold
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2000000

def signedPowerInterval (w : PowerRangeWitness) (I : RatInterval) : RatInterval :=
  ⟨if 0≤I.lo then w.lower.values.lo else -w.lower.values.hi,
    if 0≤I.hi then w.upper.values.hi else -w.upper.values.lo⟩

def SignedPowerValid (w : PowerRangeWitness) (I E : RatInterval) : Prop :=
  w.lower.Valid |I.lo| E.lo E.hi ∧ w.upper.Valid |I.hi| E.lo E.hi

instance (w : PowerRangeWitness) (I E : RatInterval) : Decidable (SignedPowerValid w I E) := by
  unfold SignedPowerValid
  infer_instance

theorem signedPowerInterval_sound {w : PowerRangeWitness} {I E : RatInterval} {p x : ℝ}
    (hp : 2<p) (hE : 0<E.lo) (he : E.Contains (p-1)) (hx : I.Contains x)
    (hv : SignedPowerValid w I E) : (signedPowerInterval w I).Contains (signedNormPower p x) := by
  have hMon := signedNormPower_mono hp.le
  obtain ⟨hLo,hHi⟩ := hv
  have a := PowerIntervalCertificate.sound hLo hE he.1 he.2
  have b := PowerIntervalCertificate.sound hHi hE he.1 he.2
  constructor
  · refine le_trans ?_ (hMon hx.1)
    by_cases sign : 0≤I.lo
    · have h : 0≤(I.lo:ℝ) := by exact_mod_cast sign
      simpa only [signedPowerInterval,if_pos sign,signedNormPower_of_nonneg hp h,abs_of_nonneg sign] using a.1
    · have h : (I.lo:ℝ)≤0 := by exact_mod_cast le_of_not_ge sign
      have A := neg_le_neg a.2
      simpa only [signedPowerInterval,if_neg sign,Rat.cast_neg,signedNormPower_of_nonpos hp h,
        abs_of_nonpos (le_of_not_ge sign)] using A
  · refine le_trans (hMon hx.2) ?_
    by_cases sign : 0≤I.hi
    · have h : 0≤(I.hi:ℝ) := by exact_mod_cast sign
      simpa only [signedPowerInterval,if_pos sign,signedNormPower_of_nonneg hp h,abs_of_nonneg sign] using b.2
    · have h : (I.hi:ℝ)≤0 := by exact_mod_cast le_of_not_ge sign
      have B := neg_le_neg b.1
      simpa only [signedPowerInterval,if_neg sign,Rat.cast_neg,signedNormPower_of_nonpos hp h,
        abs_of_nonpos (le_of_not_ge sign)] using B

structure SmallRowRayCell where
  p : RatInterval
  t : RatInterval
  a : ℚ
  b : ℚ
  wy : ℚ
  wz : ℚ
  ww : ℚ
  second : Bool


def SmallRowRayCell.slope (c : SmallRowRayCell) : RatInterval := c.p.sub (RatInterval.point 1)
def SmallRowRayCell.dual (c : SmallRowRayCell) : RatInterval := (RatInterval.point 1).add c.slope.reciprocal
def SmallRowRayCell.total (c : SmallRowRayCell) : RatInterval :=
  if c.second then (c.t.scale c.a).add (RatInterval.point c.b)
  else (RatInterval.point c.a).add (c.t.scale c.b)







end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure NormRatioTriangle where
  a : Fin 3 → ℚ
  b : Fin 3 → ℚ

def NormRatioTriangle.Contains (P : NormRatioTriangle) (a b : ℝ) : Prop :=
  ∃ weight : Fin 3 → ℝ, (∀ i,0≤weight i) ∧ (∑ i,weight i)=1 ∧
    a=∑ i,weight i*(P.a i:ℝ) ∧ b=∑ i,weight i*(P.b i:ℝ)

theorem NormRatioTriangle.projected_endpoints {P : NormRatioTriangle} {a b : ℝ}
    (h : P.Contains a b) (u v : ℝ) :
    ∃ lo hi : Fin 3, (P.a lo:ℝ)*u+P.b lo*v≤a*u+b*v ∧ a*u+b*v≤(P.a hi:ℝ)*u+P.b hi*v := by
  obtain ⟨w,hw,hs,ha,hb⟩ := h
  let f (i : Fin 3) : ℝ := (P.a i:ℝ)*u+P.b i*v
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hSum : a*u+b*v=∑ i,w i*f i := by
    rw [ha,hb,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    ring
  refine ⟨lo,hi,?_,?_⟩
  · change f lo≤a*u+b*v
    rw [hSum]
    have H := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlo i hi) (hw i)
    rwa [←Finset.sum_mul,hs,one_mul] at H
  · change a*u+b*v≤f hi
    rw [hSum]
    have H := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hhi i hi) (hw i)
    rwa [←Finset.sum_mul,hs,one_mul] at H

structure SmallRowTriangleParameters where
  exponents : RatInterval
  triangle : NormRatioTriangle
  wy : ℚ
  wz : ℚ
  ww : ℚ

def SmallRowTriangleParameters.cell (D : SmallRowTriangleParameters) (I : RatInterval) (second : Bool)
    (i : Fin 3) : SmallRowRayCell :=
  ⟨D.exponents,I,D.triangle.a i,D.triangle.b i,D.wy,D.wz,D.ww,second⟩

def smallRowRayHalf (I : RatInterval) (right : Bool) : RatInterval :=
  let mid := (I.lo+I.hi)/2
  if right then ⟨mid,I.hi⟩ else ⟨I.lo,mid⟩






def smallRowRayRoot : RatInterval := ⟨-1,1⟩



end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2700000

structure SmallRowFastWitness where
  totalSigned : PowerRangeWitness
  errorPower : PowerRangeWitness

def unsignedPowerFromSigned (w : PowerRangeWitness) (I : RatInterval) : RatInterval :=
  (signedPowerInterval w I).absolute.mul I.absolute

private theorem unsignedPowerFromSigned_sound {I : RatInterval} {w : PowerRangeWitness}
    {p x : ℝ} (hp : 2<p) (hx : I.Contains x)
    (hSigned : (signedPowerInterval w I).Contains (signedNormPower p x)) :
    (unsignedPowerFromSigned w I).Contains (|x|^p) := by
  have H := RatInterval.contains_mul (RatInterval.contains_absolute hSigned) (RatInterval.contains_absolute hx)
  rw [abs_signedNormPower hp] at H
  have power : |x|^(p-1)*|x|=|x|^p := by
    by_cases h : x=0
    · simp [h,Real.zero_rpow (show p≠0 by linarith only [hp])]
    · rw [←Real.rpow_add_one (abs_ne_zero.mpr h)]
      congr 1
      ring
  rwa [power] at H

def SmallRowRayCell.fastError (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : RatInterval :=
  (signedPowerInterval w.totalSigned c.total).sub
    (((RatInterval.point 1).add (signedPowerInterval line c.t)).scale (112769/100000))

def SmallRowRayCell.fastBudget (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : RatInterval :=
  let fixed := if c.second then c.wz else c.wy
  let varying := if c.second then c.wy else c.wz
  ((RatInterval.point fixed).add ((unsignedPowerFromSigned line c.t).scale varying)).add
    ((unsignedPowerFromSigned w.totalSigned c.total).scale c.ww)

def SmallRowRayCell.FastValid (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : Prop :=
  2<c.p.lo ∧ 0<c.slope.lo ∧ 0<c.dual.lo ∧ SignedPowerValid w.totalSigned c.total c.slope ∧
  w.errorPower.Valid (c.fastError line w).absolute c.dual ∧ w.errorPower.result.hi≤(c.fastBudget line w).lo

instance (c : SmallRowRayCell) (line : PowerRangeWitness) (w : SmallRowFastWitness) :
    Decidable (c.FastValid line w) := by
  unfold SmallRowRayCell.FastValid
  infer_instance

theorem SmallRowRayCell.fastSound {c : SmallRowRayCell} {line : PowerRangeWitness}
    {w : SmallRowFastWitness} {p t : ℝ}
    (valid : c.FastValid line w) (lineValid : SignedPowerValid line c.t c.slope)
    (hp : c.p.Contains p) (ht : c.t.Contains t) :
    if c.second then
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) c.wy c.wz c.ww t 1 (c.a*t+c.b)
    else
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) c.wy c.wz c.ww 1 t (c.a+c.b*t) := by
  obtain ⟨hP,hS,hQ,hTotalSigned,hErrorPower,check⟩ := valid
  let z := if c.second then (c.a:ℝ)*t+c.b else (c.a:ℝ)+c.b*t
  have hz : c.total.Contains z := by
    by_cases h : c.second
    · simpa only [SmallRowRayCell.total,z,if_pos h] using
        (RatInterval.contains_add (RatInterval.contains_scale ht c.a) (RatInterval.point_contains c.b))
    · simpa only [SmallRowRayCell.total,z,if_neg h] using
        (RatInterval.contains_add (RatInterval.point_contains c.a) (RatInterval.contains_scale ht c.b))
  have hp' : 2<p := (show (2:ℝ)<c.p.lo by exact_mod_cast hP).trans_le hp.1
  have hS' : c.slope.Contains (p-1) := by
    simpa only [SmallRowRayCell.slope,Rat.cast_one] using
      (RatInterval.contains_sub hp (RatInterval.point_contains (1:ℚ)))
  have hQ' : c.dual.Contains (1+1/(p-1)) := by
    simpa only [SmallRowRayCell.dual,Rat.cast_one] using
      (RatInterval.contains_add (RatInterval.point_contains (1:ℚ)) (RatInterval.contains_reciprocal hS' hS))
  have hT := signedPowerInterval_sound hp' hS hS' ht lineValid
  have hZ := signedPowerInterval_sound hp' hS hS' hz hTotalSigned
  have hError := RatInterval.contains_sub hZ
    (RatInterval.contains_scale (RatInterval.contains_add (RatInterval.point_contains (1:ℚ)) hT) (112769/100000))
  change (c.fastError line w).Contains _ at hError
  have hF := PowerRangeWitness.sound hErrorPower hQ (RatInterval.contains_absolute hError) hQ'
  have htPow := unsignedPowerFromSigned_sound hp' ht hT
  have hzPow := unsignedPowerFromSigned_sound hp' hz hZ
  let fixed := if c.second then c.wz else c.wy
  let varying := if c.second then c.wy else c.wz
  have hBudget := RatInterval.contains_add
    (RatInterval.contains_add (RatInterval.point_contains fixed) (RatInterval.contains_scale htPow varying))
    (RatInterval.contains_scale hzPow c.ww)
  change (c.fastBudget line w).Contains _ at hBudget
  have hCheck : (w.errorPower.result.hi:ℝ)≤(c.fastBudget line w).lo := by exact_mod_cast check
  have H := hF.2.trans (hCheck.trans hBudget.1)
  have hOne : signedNormPower p 1=1 := by rw [signedNormPower_of_nonneg hp' (by norm_num),Real.one_rpow]
  by_cases h : c.second <;>
    simp [SmallRowMomentBound,z,h,fixed,varying,hOne,add_comm] at H ⊢ <;> exact H

inductive SmallRowFastTree where
  | leaf (line : PowerRangeWitness) (witnesses : Fin 3 → SmallRowFastWitness)
  | split (left right : SmallRowFastTree)

def SmallRowFastTree.check (D : SmallRowTriangleParameters) (second : Bool) :
    SmallRowFastTree → RatInterval → Bool
  | .leaf line data,I => decide
      (SignedPowerValid line I ((D.cell I second 0).slope) ∧
        ∀ i : Fin 3,(D.cell I second i).FastValid line (data i))
  | .split left right,I =>
      left.check D second (smallRowRayHalf I false) && right.check D second (smallRowRayHalf I true)

theorem SmallRowFastTree.check_split {D : SmallRowTriangleParameters} {second : Bool} {I : RatInterval}
    {left right : SmallRowFastTree}
    (hL : left.check D second (smallRowRayHalf I false)=true)
    (hR : right.check D second (smallRowRayHalf I true)=true) :
    (SmallRowFastTree.split left right).check D second I=true :=
  Bool.and_eq_true_iff.mpr ⟨hL,hR⟩

private theorem small_row_ray_half_covers {I : RatInterval} {t : ℝ} (h : I.Contains t) :
    (smallRowRayHalf I false).Contains t ∨ (smallRowRayHalf I true).Contains t := by
  rcases le_or_gt t (((I.lo+I.hi)/2:ℚ):ℝ) with hM | hM
  · exact Or.inl ⟨h.1,hM⟩
  · exact Or.inr ⟨hM.le,h.2⟩

theorem SmallRowFastTree.sound (D : SmallRowTriangleParameters) (second : Bool) (tree : SmallRowFastTree)
    {I : RatInterval} {p t : ℝ} (checked : tree.check D second I=true)
    (hp : D.exponents.Contains p) (ht : I.Contains t) (i : Fin 3) :
    if second then
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww t 1 (D.triangle.a i*t+D.triangle.b i)
    else
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww 1 t (D.triangle.a i+D.triangle.b i*t) := by
  induction tree generalizing I with
  | leaf line data =>
    have H : SignedPowerValid line I ((D.cell I second 0).slope) ∧
        ∀ j : Fin 3,(D.cell I second j).FastValid line (data j) := of_decide_eq_true checked
    exact SmallRowRayCell.fastSound (H.2 i) H.1 hp ht
  | split left right ihL ihR =>
    have h := Bool.and_eq_true_iff.mp checked
    rcases small_row_ray_half_covers ht with L | R
    · exact ihL h.1 L
    · exact ihR h.2 R

theorem small_row_triangle_of_fast_trees {D : SmallRowTriangleParameters} (first second : SmallRowFastTree)
    (firstChecked : first.check D false smallRowRayRoot=true)
    (secondChecked : second.check D true smallRowRayRoot=true) (hw : D.ww≤1)
    {p a b : ℝ} (hp : D.exponents.Contains p) (hp' : 2<p) (hAB : D.triangle.Contains a b) (u v : ℝ) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww u v (a*u+b*v) := by
  have hp₁ : 0<p-1 := by linarith only [hp']
  have qOne : (1:ℝ)≤1+1/(p-1) := le_add_of_nonneg_right (one_div_nonneg.mpr hp₁.le)
  have hConj : (p-1)*(1+1/(p-1))=p := by
    field_simp [show p-1≠0 by linarith only [hp']]
    ring
  have bound (i : Fin 3) : SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      D.wy D.wz D.ww u v ((D.triangle.a i:ℝ)*u+D.triangle.b i*v) := by
    apply small_row_moment_of_unit_rays hp' (zero_lt_one.trans_le qOne) hConj
    · intro t ht
      have ht' : smallRowRayRoot.Contains t := by simpa [smallRowRayRoot,RatInterval.Contains,abs_le] using ht
      exact first.sound D false firstChecked hp ht' i
    · intro t ht
      have ht' : smallRowRayRoot.Contains t := by simpa [smallRowRayRoot,RatInterval.Contains,abs_le] using ht
      exact second.sound D true secondChecked hp ht' i
  obtain ⟨lo,hi,low,high⟩ := NormRatioTriangle.projected_endpoints hAB u v
  exact small_row_moment_of_bracket hp' qOne hConj (by exact_mod_cast hw) low high (bound lo) (bound hi)


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4489583273129/8000000000000:ℚ),(4154095273129/8000000000000:ℚ),(315713/1000000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (521147697316,528225605441)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293), powerIntervalFromScaled (1066432811/3212184000:ℚ) (893884597555,903795392965)⟩,⟨powerIntervalFromScaled (217498004593010057/500000000000000000:ℚ) (2969291457420,2974473161072), powerIntervalFromScaled (694627080340697333/1000000000000000000:ℚ) (5877068490695,5881555744147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235)⟩,⟨powerIntervalFromScaled (206200371179510057/500000000000000000:ℚ) (2747011421704,2752112696559), powerIntervalFromScaled (678792703011597333/1000000000000000000:ℚ) (5682669235931,5687282750470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (521147697316,528225605441), powerIntervalFromScaled (1557/4000:ℚ) (1266486837367,1278493117114)⟩,⟨powerIntervalFromScaled (198763118385560057/500000000000000000:ℚ) (2603686194087,2608722027947), powerIntervalFromScaled (672703339078397333/1000000000000000000:ℚ) (5608459340924,5613118554871)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (893884597555,903795392965), powerIntervalFromScaled (79676453/200761500:ℚ) (1321425054722,1333693520803)⟩,⟨powerIntervalFromScaled (294775393725558537/500000000000000000:ℚ) (4626533701669,4631657047711), powerIntervalFromScaled (71844291749783311/100000000000000000:ℚ) (6173296854024,6177574063047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405)⟩,⟨powerIntervalFromScaled (282411209895458537/500000000000000000:ℚ) (4346203515421,4351406959270), powerIntervalFromScaled (69598099217363311/100000000000000000:ℚ) (5893785711925,5898261672370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1266486837367,1278493117114), powerIntervalFromScaled (3633/8000:ℚ) (1775064546174,1789132050368)⟩,⟨powerIntervalFromScaled (272003467247308537/500000000000000000:ℚ) (4114547371319,4119797479374), powerIntervalFromScaled (68118269351663311/100000000000000000:ℚ) (5711879290508,5716474434677)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1321425054722,1333693520803), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1569515364381,1582843127091)⟩,⟨powerIntervalFromScaled (647701408183395661/1000000000000000000:ℚ) (5307005516807,5311835679945), powerIntervalFromScaled (713323188011433969/1000000000000000000:ℚ) (6109230322878,6113554722162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544)⟩,⟨powerIntervalFromScaled (622228068838095661/1000000000000000000:ℚ) (5005310980928,5010287611751), powerIntervalFromScaled (688700027096133969/1000000000000000000:ℚ) (5804061169264,5808596939186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1775064546174,1789132050368), powerIntervalFromScaled (1557/3200:ℚ) (2064588999459,2079515791439)⟩,⟨powerIntervalFromScaled (598034141748595661/1000000000000000000:ℚ) (4723965341632,4729055060946), powerIntervalFromScaled (667959238866233969/1000000000000000000:ℚ) (5550856946571,5555550662373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1569515364381,1582843127091), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (658151281528304321/1000000000000000000:ℚ) (5432364603596,5437126584973), powerIntervalFromScaled (723603587094302759/1000000000000000000:ℚ) (6238087985767,6242316500571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (632156553222304321/1000000000000000000:ℚ) (5122238574162,5127161452425), powerIntervalFromScaled (698219967881802759/1000000000000000000:ℚ) (5921463865158,5925920978651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2064588999459,2079515791439), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (604307592992104321/1000000000000000000:ℚ) (4796425547946,4801488385268), powerIntervalFromScaled (674096223586502759/1000000000000000000:ℚ) (5625407083110,5630055983907)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2136070538695,2151179775473)⟩,⟨powerIntervalFromScaled (82964773372599271/125000000000000000:ℚ) (5499521108709,5504244850266), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818)⟩,⟨powerIntervalFromScaled (79678973668286771/125000000000000000:ℚ) (5184709345292,5189601929461), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (8823/16000:ℚ) (2715669342342,2731881936348)⟩,⟨powerIntervalFromScaled (75705996361661771/125000000000000000:ℚ) (4811952218338,4817009090193), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2136070538695,2151179775473), powerIntervalFromScaled (6558026051/12848736000:ℚ) (2292603137079,2308074139465)⟩,⟨powerIntervalFromScaled (340344769824949461/500000000000000000:ℚ) (5705848192924,5710447147681), powerIntervalFromScaled (714874750564419179/1000000000000000000:ℚ) (6128623840745,6132934056391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2555547051632,2571517205608)⟩,⟨powerIntervalFromScaled (327172616517799461/500000000000000000:ℚ) (5386599852369,5391387211086), powerIntervalFromScaled (688646179831919179/1000000000000000000:ℚ) (5803399214424,5807935418239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2715669342342,2731881936348), powerIntervalFromScaled (3633/6400:ℚ) (2893657183977,2910088683238)⟩,⟨powerIntervalFromScaled (310244042636299461/500000000000000000:ℚ) (4984906832883,4989892444455), powerIntervalFromScaled (656914870199719179/1000000000000000000:ℚ) (5417484376775,5422254670424)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (6558026051/12848736000:ℚ) (2292603137079,2308074139465), powerIntervalFromScaled (845802061/1606092000:ℚ) (2455168600771,2470963544447)⟩,⟨powerIntervalFromScaled (679802285507899567/1000000000000000000:ℚ) (5695002434883,5699608219220), powerIntervalFromScaled (356978584343315701/500000000000000000:ℚ) (6117152331477,6121470947579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2555547051632,2571517205608), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382)⟩,⟨powerIntervalFromScaled (653459581814399567/1000000000000000000:ℚ) (5375968065779,5380761240303), powerIntervalFromScaled (343831388615665701/500000000000000000:ℚ) (5791314233225,5795858339365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/6400:ℚ) (2893657183977,2910088683238), powerIntervalFromScaled (4671/8000:ℚ) (3077801010121,3094406317438)⟩,⟨powerIntervalFromScaled (617458008208799567/1000000000000000000:ℚ) (4949436867076,4954437804912), powerIntervalFromScaled (326925881998415701/500000000000000000:ℚ) (5380675195924,5385465799270)⟩⟩]))

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2455168600771,2470963544447), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2798541110764,2814862058116)⟩,⟨powerIntervalFromScaled (132039992199607449/200000000000000000:ℚ) (5457048720637,5461796784250), powerIntervalFromScaled (45333538271342401/62500000000000000:ℚ) (6259893417756,6264105326874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246)⟩,⟨powerIntervalFromScaled (126808307417007449/200000000000000000:ℚ) (5144533712764,5149445904195), powerIntervalFromScaled (43689751125348651/62500000000000000:ℚ) (5931561988209,5936012179297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3077801010121,3094406317438), powerIntervalFromScaled (9861/16000:ℚ) (3464688046869,3481497823418)⟩,⟨powerIntervalFromScaled (118707276893567449/200000000000000000:ℚ) (4672228900717,4677336838913), powerIntervalFromScaled (41442085712904901/62500000000000000:ℚ) (5491729080785,5496457319857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2798541110764,2814862058116), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (162780174501371751/250000000000000000:ℚ) (5347922750715,5352731121666), powerIntervalFromScaled (11190890694820577/15625000000000000:ℚ) (6145416722624,6149714585486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249)⟩,⟨powerIntervalFromScaled (156347999754846751/250000000000000000:ℚ) (5042480309958,5047440274472), powerIntervalFromScaled (10782586705964327/15625000000000000:ℚ) (5821101822288,5825626385260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3464688046869,3481497823418), powerIntervalFromScaled (519/800:ℚ) (3876586171123,3893396807830)⟩,⟨powerIntervalFromScaled (145023661790321751/250000000000000000:ℚ) (4518685293060,4523842423646), powerIntervalFromScaled (20300072214313029/31250000000000000:ℚ) (5329740638830,5334558749097)⟩⟩])

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (527096249/803046000:ℚ) (3977016660416,3993796346001)⟩,⟨powerIntervalFromScaled (119078834526778207/200000000000000000:ℚ) (4693576796520,4698677316234), powerIntervalFromScaled (722753503159916351/1000000000000000000:ℚ) (6227400731069,6231637344721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445)⟩,⟨powerIntervalFromScaled (114255830617898207/200000000000000000:ℚ) (4418867039356,4424052148056), powerIntervalFromScaled (697037504450216351/1000000000000000000:ℚ) (5906841204960,5911308298682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3876586171123,3893396807830), powerIntervalFromScaled (5709/8000:ℚ) (4776386065488,4792528697651)⟩,⟨powerIntervalFromScaled (103104187493778207/200000000000000000:ℚ) (3804076152159,3809359224831), powerIntervalFromScaled (651741431694216351/1000000000000000000:ℚ) (5355361407147,5360165767964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (3977016660416,3993796346001), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (273943112970870491/500000000000000000:ℚ) (4157416976396,4162659830319), powerIntervalFromScaled (675828372296485881/1000000000000000000:ℚ) (5646505196510,5651141156188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063)⟩,⟨powerIntervalFromScaled (263208879316320491/500000000000000000:ℚ) (3921935982211,3927210671132), powerIntervalFromScaled (651701240002685881/1000000000000000000:ℚ) (5354879665467,5359684286438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4776386065488,4792528697651), powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354)⟩,⟨powerIntervalFromScaled (229506703951770491/500000000000000000:ℚ) (3211436915175,3216679068440), powerIntervalFromScaled (595891431789285881/1000000000000000000:ℚ) (4699296005070,4704394513638)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (319404634979762769/500000000000000000:ℚ) (5201061008528,5205945484323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (308655278190212769/500000000000000000:ℚ) (4947712834923,4952714508422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (274892553861162769/500000000000000000:ℚ) (4178452175724,4183691237687)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (593439889017/1250000000000:ℚ) (3373315494098,3378583301389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (434529073097/1000000000000:ℚ) (2964643216095,2969823489011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (519/400:ℚ) (17643066010601,17689075381827)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6412175381827/10000000000000:ℚ) (5229687710821,5234557813853)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19863153332764,19925782647897)⟩,⟨powerIntervalFromScaled (67677842837178207/200000000000000000:ℚ) (2058507845377,2063185166903), powerIntervalFromScaled (810728303127785881/1000000000000000000:ℚ) (7363342972888,7366579814838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983)⟩,⟨powerIntervalFromScaled (59686769685538207/200000000000000000:ℚ) (1713770658219,1718116789565), powerIntervalFromScaled (742977988136385881/1000000000000000000:ℚ) (6483217655446,6487253286870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17643066010601,17689075381827), powerIntervalFromScaled (5709/4000:ℚ) (21717514125538,21794911665960)⟩,⟨powerIntervalFromScaled (100740081658818207/200000000000000000:ℚ) (3677511954883,3682798186748), powerIntervalFromScaled (997641204934085881/1000000000000000000:ℚ) (9965610511481,9965659806987)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19863153332764,19925782647897), powerIntervalFromScaled (28806689/20076150:ℚ) (21971117584415,22050593210430)⟩,⟨powerIntervalFromScaled (134524300017207449/200000000000000000:ℚ) (5607464075827,5612123893137), powerIntervalFromScaled (7388675285843101/7812500000000000:ℚ) (9218597988318,9219675051837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21143581854294,21216327281345)⟩,⟨powerIntervalFromScaled (121077448713147449/200000000000000000:ℚ) (4808930768887,4813988807249), powerIntervalFromScaled (26947620114981779/31250000000000000:ℚ) (8056778081791,8059278166608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21717514125538,21794911665960), powerIntervalFromScaled (11937/8000:ℚ) (23927391247131,24023340840489)⟩,⟨powerIntervalFromScaled (171611515872687449/200000000000000000:ℚ) (7998699518357,8001264701709), powerIntervalFromScaled (35719537487306779/31250000000000000:ℚ) (12149693025952,12153095437480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (28806689/20076150:ℚ) (21971117584415,22050593210430), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241)⟩,⟨powerIntervalFromScaled (102570990371199271/125000000000000000:ℚ) (7494066351125,7497171212626), powerIntervalFromScaled (558562455709315701/500000000000000000:ℚ) (11750761177373,11753487593947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21143581854294,21216327281345), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (92226793744686771/125000000000000000:ℚ) (6417595969092,6421684560475), powerIntervalFromScaled (508363442410915701/500000000000000000:ℚ) (10244574987198,10244930953444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23927391247131,24023340840489), powerIntervalFromScaled (1557/1000:ℚ) (26253618821724,26370117293348)⟩,⟨powerIntervalFromScaled (127024411155149271/125000000000000000:ℚ) (10236773709859,10237118190845), powerIntervalFromScaled (662424605864665701/500000000000000000:ℚ) (15064343832259,15073222446981)⟩⟩])))

private theorem firstRLChecked : firstRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26534570692999,26653617290082)⟩,⟨powerIntervalFromScaled (970067273461095661/1000000000000000000:ℚ) (9566380649249,9566989610296), powerIntervalFromScaled (1290536852540602759/1000000000000000000:ℚ) (14499415889812,14507164170912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206)⟩,⟨powerIntervalFromScaled (870522392105495661/1000000000000000000:ℚ) (8168758731939,8171131609637), powerIntervalFromScaled (1171857977153002759/1000000000000000000:ℚ) (12598671250810,12602857002382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (26253618821724,26370117293348), powerIntervalFromScaled (519/320:ℚ) (28697091824232,28836202135206)⟩,⟨powerIntervalFromScaled (1175967603064895661/1000000000000000000:ℚ) (12663080166635,12667380203533), powerIntervalFromScaled (1508795337053002759/1000000000000000000:ℚ) (18205252021481,18220943146270)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26534570692999,26653617290082), powerIntervalFromScaled (2052018533/1284873600:ℚ) (27748499464992,27878712409122)⟩,⟨powerIntervalFromScaled (1163819531516856299/1000000000000000000:ℚ) (12472985259679,12476949365790), powerIntervalFromScaled (134032261816553311/100000000000000000:ℚ) (15321306689120,15330709617764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26477042479922,26595566192361)⟩,⟨powerIntervalFromScaled (1046198081315656299/1000000000000000000:ℚ) (10679970342960,10680980688787), powerIntervalFromScaled (121200799648943311/100000000000000000:ℚ) (13232315391870,13237645713142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28697091824232,28836202135206), powerIntervalFromScaled (26469/16000:ℚ) (29963066752351,30114276755461)⟩,⟨powerIntervalFromScaled (1380071644640156299/1000000000000000000:ℚ) (15987614099474,15998405257372), powerIntervalFromScaled (156387905279943311/100000000000000000:ℚ) (19181404582686,19199379015217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (2052018533/1284873600:ℚ) (27748499464992,27878712409122), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28991874406278,29133779443324)⟩,⟨powerIntervalFromScaled (621195043015308537/500000000000000000:ℚ) (13718232192943,13724469973106), powerIntervalFromScaled (142562231849305211/100000000000000000:ℚ) (16762012829586,16774467605502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26477042479922,26595566192361), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474)⟩,⟨powerIntervalFromScaled (557622193761808537/500000000000000000:ℚ) (11721959174279,11724637532772), powerIntervalFromScaled (128733951730805211/100000000000000000:ℚ) (14447119826040,14454765056040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29963066752351,30114276755461), powerIntervalFromScaled (6747/4000:ℚ) (31258675140061,31422524551284)⟩,⟨powerIntervalFromScaled (731923407383258537/500000000000000000:ℚ) (17420652344117,17434562735981), powerIntervalFromScaled (165449682928905211/100000000000000000:ℚ) (20821566485702,20843536920323)⟩⟩]))

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28991874406278,29133779443324), powerIntervalFromScaled (10676873539/6424368000:ℚ) (30264802290598,30418933122067)⟩,⟨powerIntervalFromScaled (1321302262579959881/1000000000000000000:ℚ) (15005632811857,15014392513548), powerIntervalFromScaled (1511331421016697333/1000000000000000000:ℚ) (18249842603426,18265636415152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716)⟩,⟨powerIntervalFromScaled (1184306277152759881/1000000000000000000:ℚ) (12794085564662,12798619507368), powerIntervalFromScaled (1362746384281597333/1000000000000000000:ℚ) (15696100409573,15706279183977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (31258675140061,31422524551284), powerIntervalFromScaled (27507/16000:ℚ) (32584020750455,32761057055985)⟩,⟨powerIntervalFromScaled (1547982335958259881/1000000000000000000:ℚ) (18898056474022,18915360588674), powerIntervalFromScaled (1745543814408497333/1000000000000000000:ℚ) (22511343685809,22537625841048)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (30264802290598,30418933122067), powerIntervalFromScaled (1360657997/803046000:ℚ) (31567388162579,31734286339258)⟩,⟨powerIntervalFromScaled (1400543770250774001/1000000000000000000:ℚ) (16334235991949,16345765256900), powerIntervalFromScaled (1597435750489760869/1000000000000000000:ℚ) (19783849372607,19803268953244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501)⟩,⟨powerIntervalFromScaled (1253369951002174001/1000000000000000000:ℚ) (13895185121451,13901759571073), powerIntervalFromScaled (1438212830614060869/1000000000000000000:ℚ) (16978078146622,16991006393543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32584020750455,32761057055985), powerIntervalFromScaled (14013/8000:ℚ) (33939205722874,34129984078650)⟩,⟨powerIntervalFromScaled (1632465616236474001/1000000000000000000:ℚ) (20418935784875,20439907435434), powerIntervalFromScaled (1837005524428960869/1000000000000000000:ℚ) (24249838298168,24280747384243)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31567388162579,31734286339258), powerIntervalFromScaled (21978918389/12848736000:ℚ) (32229835212650,32403322568136)⟩,⟨powerIntervalFromScaled (1505785046103184909/1000000000000000000:ℚ) (18152368123539,18167937666930), powerIntervalFromScaled (404064800410580251/250000000000000000:ℚ) (20124334038130,20144582124356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30599255735899,30756640383982)⟩,⟨powerIntervalFromScaled (1348104367273284909/1000000000000000000:ℚ) (15451049990285,15460720016556), powerIntervalFromScaled (362897745806730251/250000000000000000:ℚ) (17208608376675,17222046160420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33939205722874,34129984078650), powerIntervalFromScaled (56571/32000:ℚ) (34628019458074,34825879392538)⟩,⟨powerIntervalFromScaled (1742966802132684909/1000000000000000000:ℚ) (22462950159291,22489106219623), powerIntervalFromScaled (464628721020630251/250000000000000000:ℚ) (24664533897921,24696573727019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (21978918389/12848736000:ℚ) (32229835212650,32403322568136), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32899735398680,33079950217677)⟩,⟨powerIntervalFromScaled (386586932713304767/250000000000000000:ℚ) (18868995790438,18886231500787), powerIntervalFromScaled (414720263097511213/250000000000000000:ℚ) (20901983735451,20924155008481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30599255735899,30756640383982), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109)⟩,⟨powerIntervalFromScaled (345822445794529767/250000000000000000:ℚ) (16041947186763,16052853333372), powerIntervalFromScaled (372170760058311213/250000000000000000:ℚ) (17852842494155,17867727630295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (34628019458074,34825879392538), powerIntervalFromScaled (5709/3200:ℚ) (35324330628256,35529413762592)⟩,⟨powerIntervalFromScaled (446541538848904767/250000000000000000:ℚ) (23278482568986,23306783417584), powerIntervalFromScaled (475956851720386213/250000000000000000:ℚ) (25545323006107,25579797615968)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32899735398680,33079950217677), powerIntervalFromScaled (22395699263/12848736000:ℚ) (33577101391539,33764182911482)⟩,⟨powerIntervalFromScaled (793494192590586927/500000000000000000:ℚ) (19595661767818,19614627044482), powerIntervalFromScaled (1701592358477842107/1000000000000000000:ℚ) (21690472316901,21714636168596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458)⟩,⟨powerIntervalFromScaled (709235185187386927/500000000000000000:ℚ) (16639665515331,16651853964148), powerIntervalFromScaled (1525779866675442107/1000000000000000000:ℚ) (18504532879287,18520916211634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (35324330628256,35529413762592), powerIntervalFromScaled (57609/32000:ℚ) (36028151568334,36240600455544)⟩,⟨powerIntervalFromScaled (914723954069386927/500000000000000000:ℚ) (24104653426220,24135169047088), powerIntervalFromScaled (1949234112884042107/1000000000000000000:ℚ) (26437598058978,26474583855018)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (22395699263/12848736000:ℚ) (33577101391539,33764182911482), powerIntervalFromScaled (226040897/128487360:ℚ) (34261945764880,34456034169900)⟩,⟨powerIntervalFromScaled (813852843818210057/500000000000000000:ℚ) (20332270193361,20353028346525), powerIntervalFromScaled (1744391663602106491/1000000000000000000:ℚ) (22489703494250,22515929244919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643)⟩,⟨powerIntervalFromScaled (726822315153810057/500000000000000000:ℚ) (17244082697544,17257599286177), powerIntervalFromScaled (1562879817276406491/1000000000000000000:ℚ) (19163554990003,19181487016677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (36028151568334,36240600455544), powerIntervalFromScaled (3633/2000:ℚ) (36739494521607,36959452640789)⟩,⟨powerIntervalFromScaled (936405352657960057/500000000000000000:ℚ) (24941370505572,24974170786628), powerIntervalFromScaled (1994733510691006491/1000000000000000000:ℚ) (27341266027484,27380839337901)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (34261945764880,34456034169900), powerIntervalFromScaled (22812480137/12848736000:ℚ) (34954280996780,35155517411750)⟩,⟨powerIntervalFromScaled (1668498351827875209/1000000000000000000:ℚ) (21078728201626,21101342450869), powerIntervalFromScaled (1787277550336501391/1000000000000000000:ℚ) (23299583881978,23327940778467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711)⟩,⟨powerIntervalFromScaled (1488811101106575209/1000000000000000000:ℚ) (17855079549298,17869969770349), powerIntervalFromScaled (1599981287332601391/1000000000000000000:ℚ) (19829787287787,19849318159970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36739494521607,36959452640789), powerIntervalFromScaled (58647/32000:ℚ) (37458371641257,37685983391965)⟩,⟨powerIntervalFromScaled (1916253227500575209/1000000000000000000:ℚ) (25788544181201,25823698912975), powerIntervalFromScaled (2040324148358001391/1000000000000000000:ℚ) (28256236422662,28298473496614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (34954280996780,35155517411750), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35654119471336,35862645956018)⟩,⟨powerIntervalFromScaled (854682562451667077/500000000000000000:ℚ) (21834945748116,21859479221094), powerIntervalFromScaled (183024863842958169/100000000000000000:ℚ) (24120022831501,24150580045419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502)⟩,⟨powerIntervalFromScaled (761984178017567077/500000000000000000:ℚ) (18472539807512,18488848807957), powerIntervalFromScaled (163708271097798169/100000000000000000:ℚ) (20503111074220,20524290595049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (37458371641257,37685983391965), powerIntervalFromScaled (29583/16000:ℚ) (38184794991809,38420205688500)⟩,⟨powerIntervalFromScaled (979887094675517077/500000000000000000:ℚ) (26646087287661,26683666162089), powerIntervalFromScaled (208600461167778169/100000000000000000:ℚ) (29182421162795,29227398168698)⟩⟩])

private theorem firstRRRLLLChecked : firstRRRLLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def firstRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35654119471336,35862645956018), powerIntervalFromScaled (23229261011/12848736000:ℚ) (36361473480222,36577433023499)⟩,⟨powerIntervalFromScaled (437576196530376909/250000000000000000:ℚ) (22600835447709,22627351178943), powerIntervalFromScaled (1873303583204835531/1000000000000000000:ℚ) (24950932278534,24983758904594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982)⟩,⟨powerIntervalFromScaled (389778750507751909/250000000000000000:ℚ) (19096349970820,19114122551501), powerIntervalFromScaled (1674182559553135531/1000000000000000000:ℚ) (21183410340413,21206287963987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (38184794991809,38420205688500), powerIntervalFromScaled (11937/6400:ℚ) (38918776550553,39162132417108)⟩,⟨powerIntervalFromScaled (500843084542201909/250000000000000000:ℚ) (27513914991150,27553987600455), powerIntervalFromScaled (2131773522565735531/1000000000000000000:ℚ) (30119734450257,30167527474180)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (36361473480222,36577433023499), powerIntervalFromScaled (46666912459/25697472000:ℚ) (36717972626290,36937702608487)⟩,⟨powerIntervalFromScaled (903131648920018249/500000000000000000:ℚ) (23660977459193,23690298521347), powerIntervalFromScaled (1880222161065890491/1000000000000000000:ℚ) (25085273043327,25118470368486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34717610255046,34916395951337)⟩,⟨powerIntervalFromScaled (804598415332518249/500000000000000000:ℚ) (19996374170895,20016309909191), powerIntervalFromScaled (1678091495350890491/1000000000000000000:ℚ) (21255492787137,21278552199843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (38918776550553,39162132417108), powerIntervalFromScaled (119889/64000:ℚ) (39288605377390,39535988945550)⟩,⟨powerIntervalFromScaled (1030996802436568249/500000000000000000:ℚ) (28694423454370,28737951445873), powerIntervalFromScaled (2140050794772190491/1000000000000000000:ℚ) (30290236041360,30338545873362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (46666912459/25697472000:ℚ) (36717972626290,36937702608487), powerIntervalFromScaled (2929706431/1606092000:ℚ) (37076355224208,37299891738395)⟩,⟨powerIntervalFromScaled (114185378757210683/62500000000000000:ℚ) (24057035768540,24087422615113), powerIntervalFromScaled (47540733590301873/25000000000000000:ℚ) (25502373708674,25536728564963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34717610255046,34916395951337), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532)⟩,⟨powerIntervalFromScaled (101683113936935683/62500000000000000:ℚ) (20318154726316,20338878156932), powerIntervalFromScaled (42411690240644373/25000000000000000:ℚ) (21595382558093,21619303888315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (39288605377390,39535988945550), powerIntervalFromScaled (15051/8000:ℚ) (39660328208934,39911776373263)⟩,⟨powerIntervalFromScaled (130251833451585683/62500000000000000:ℚ) (29142178510675,29187035575867), powerIntervalFromScaled (54070445177471873/25000000000000000:ℚ) (30760761083312,30810504283429)⟩⟩]))

private theorem firstRRRLLRChecked : firstRRRLLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split firstRRRLLL firstRRRLLR

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split firstRRRLLLChecked firstRRRLLRChecked

private def firstRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (37076355224208,37299891738395), powerIntervalFromScaled (47083693333/25697472000:ℚ) (37436622785111,37664002038913)⟩,⟨powerIntervalFromScaled (230960826005057947/125000000000000000:ℚ) (24455491654232,24486960224296), powerIntervalFromScaled (961528261969889859/500000000000000000:ℚ) (25922016605512,25957545975323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732)⟩,⟨powerIntervalFromScaled (205582452579520447/125000000000000000:ℚ) (20641482401960,20663004711374), powerIntervalFromScaled (857421136460839859/500000000000000000:ℚ) (21936930614952,21961725836654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (39660328208934,39911776373263), powerIntervalFromScaled (120927/64000:ℚ) (40033946518424,40289496285661)⟩,⟨powerIntervalFromScaled (263260488314132947/125000000000000000:ℚ) (29592486262784,29638689986066), powerIntervalFromScaled (1092802974307289859/500000000000000000:ℚ) (31233993077606,31285188363120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (47083693333/25697472000:ℚ) (37436622785111,37664002038913), powerIntervalFromScaled (4729208377/2569747200:ℚ) (37798776814636,38030035129887)⟩,⟨powerIntervalFromScaled (934212399341597933/500000000000000000:ℚ) (24856335055803,24888901276315), powerIntervalFromScaled (1944503547769110239/1000000000000000000:ℚ) (26344191628147,26380912483767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220)⟩,⟨powerIntervalFromScaled (831193029869347933/500000000000000000:ℚ) (20966343897540,20988676228537), powerIntervalFromScaled (1733215308502410239/1000000000000000000:ℚ) (22280123414973,22305804458479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (40033946518424,40289496285661), powerIntervalFromScaled (60723/32000:ℚ) (40409461773901,40669150262629)⟩,⟨powerIntervalFromScaled (1064078586007247933/500000000000000000:ℚ) (30045336858858,30092904811717), powerIntervalFromScaled (2208415061043310239/1000000000000000000:ℚ) (31709922114525,31762588191941)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (37798776814636,38030035129887), powerIntervalFromScaled (47500474207/25697472000:ℚ) (38162818812964,38397992625367)⟩,⟨powerIntervalFromScaled (2951844516951297/1562500000000000:ℚ) (25259556047014,25293235832757), powerIntervalFromScaled (491492565673578127/250000000000000000:ℚ) (26768888803110,26806818106639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440)⟩,⟨powerIntervalFromScaled (10500681114153313/6250000000000000:ℚ) (21292726053795,21315879505455), powerIntervalFromScaled (437896635400403127/250000000000000000:ℚ) (22624947554547,22651526306506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (40409461773901,40669150262629), powerIntervalFromScaled (24393/12800:ℚ) (40786875438248,41050739878571)⟩,⟨powerIntervalFromScaled (13439056167345813/6250000000000000:ℚ) (30500720567100,30549670308056), powerIntervalFromScaled (557811247003678127/250000000000000000:ℚ) (32188538402943,32242693967911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (47500474207/25697472000:ℚ) (38162818812964,38397992625367), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38528750274865,38767876133651)⟩,⟨powerIntervalFromScaled (47748838626141059/25000000000000000:ℚ) (25665144832372,25699954085900), powerIntervalFromScaled (993728259073167961/500000000000000000:ℚ) (27196098285766,27235252989038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027)⟩,⟨powerIntervalFromScaled (42445705399303559/25000000000000000:ℚ) (21620615849041,21644601476728), powerIntervalFromScaled (884977899691967961/500000000000000000:ℚ) (22971389765829,22998878069180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (40786875438248,41050739878571), powerIntervalFromScaled (30621/16000:ℚ) (41166188969232,41434266702451)⟩,⟨powerIntervalFromScaled (54308980189351059/25000000000000000:ℚ) (30958627772905,31008976847457), powerIntervalFromScaled (1127047787513167961/500000000000000000:ℚ) (32669832267527,32725496004766)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38528750274865,38767876133651), powerIntervalFromScaled (47917255081/25697472000:ℚ) (38896572689743,39139687257334)⟩,⟨powerIntervalFromScaled (193074382345085571/100000000000000000:ℚ) (26073091743770,26109046355355), powerIntervalFromScaled (1004481082678117129/500000000000000000:ℚ) (27625810357045,27666207401553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852)⟩,⟨powerIntervalFromScaled (171554361437845571/100000000000000000:ℚ) (21950000395861,21974829211219), powerIntervalFromScaled (894161455454017129/500000000000000000:ℚ) (23319436913513,23347846567448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (41166188969232,41434266702451), powerIntervalFromScaled (123003/64000:ℚ) (41547403819541,41819732297833)⟩,⟨powerIntervalFromScaled (219448769288755571/100000000000000000:ℚ) (31419048976080,31470814916659), powerIntervalFromScaled (1138483334703067129/500000000000000000:ℚ) (33153794146010,33210984729233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (47917255081/25697472000:ℚ) (38896572689743,39139687257334), powerIntervalFromScaled (24062822759/12848736000:ℚ) (39266287541675,39513427593348)⟩,⟨powerIntervalFromScaled (1951551189878490071/1000000000000000000:ℚ) (26483387237266,26520503084850), powerIntervalFromScaled (253810882164919777/125000000000000000:ℚ) (28058015420280,28099671737099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053)⟩,⟨powerIntervalFromScaled (1733255016724490071/1000000000000000000:ℚ) (22280866937888,22306549908833), powerIntervalFromScaled (225835963386232277/125000000000000000:ℚ) (23669075991692,23698418751634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (41547403819541,41819732297833), powerIntervalFromScaled (61761/32000:ℚ) (41930521436825,42207138222924)⟩,⟨powerIntervalFromScaled (2216634302858290071/1000000000000000000:ℚ) (31881974788176,31935175114090), powerIntervalFromScaled (287482265034619777/125000000000000000:ℚ) (33640414586579,33699150678417)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (39266287541675,39513427593348), powerIntervalFromScaled (9666807191/5139494400:ℚ) (39637896309456,39889098733012)⟩,⟨powerIntervalFromScaled (986187754873418967/500000000000000000:ℚ) (26896021889956,26934314839098), powerIntervalFromScaled (2052031048761562883/1000000000000000000:ℚ) (28492703998182,28535636507902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073)⟩,⟨powerIntervalFromScaled (875481133971668967/500000000000000000:ℚ) (22613202846727,22639750897444), powerIntervalFromScaled (1825050020667662883/1000000000000000000:ℚ) (24020294120857,24050581698425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (41930521436825,42207138222924), powerIntervalFromScaled (124041/64000:ℚ) (42315543263732,42596486030616)⟩,⟨powerIntervalFromScaled (1119399449630918967/500000000000000000:ℚ) (32347395929894,32402048147286), powerIntervalFromScaled (2322769778521962883/1000000000000000000:ℚ) (34129684245344,34189984497280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (39637896309456,39889098733012), powerIntervalFromScaled (6067803299/3212184000:ℚ) (40011400466640,40266702262073)⟩,⟨powerIntervalFromScaled (1993216650047893181/1000000000000000000:ℚ) (27310986396974,27350472300805), powerIntervalFromScaled (1036796998052765059/500000000000000000:ℚ) (28929866729906,28974092342560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695)⟩,⟨powerIntervalFromScaled (1768665214628093181/1000000000000000000:ℚ) (22946995618970,22974419629912), powerIntervalFromScaled (921704843083865059/500000000000000000:ℚ) (24373078544989,24404322607976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (42315543263732,42596486030616), powerIntervalFromScaled (1557/800:ℚ) (42702470737950,42987777268524)⟩,⟨powerIntervalFromScaled (2260981345475493181/1000000000000000000:ℚ) (32815303228582,32871424830383), powerIntervalFromScaled (1172850748375315059/500000000000000000:ℚ) (34621593883889,34683476936183)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (40011400466640,40266702262073), powerIntervalFromScaled (48750816829/25697472000:ℚ) (40386801481578,40646239760748)⟩,⟨powerIntervalFromScaled (2014074479316718233/1000000000000000000:ℚ) (27728271568585,27768966267762), powerIntervalFromScaled (523793939359382311/250000000000000000:ℚ) (29369494368207,29415029983202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078)⟩,⟨powerIntervalFromScaled (1786363705000518233/1000000000000000000:ℚ) (23282232873310,23310543681200), powerIntervalFromScaled (465441634967632311/250000000000000000:ℚ) (24727416628741,24759628801090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (42702470737950,42987777268524), powerIntervalFromScaled (125079/64000:ℚ) (43091305292242,43381013479024)⟩,⟨powerIntervalFromScaled (2283181506447718233/1000000000000000000:ℚ) (33285687615816,33343296081698), powerIntervalFromScaled (592163282316282311/250000000000000000:ℚ) (35116134366879,35179618848507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (40386801481578,40646239760748), powerIntervalFromScaled (24479603633/12848736000:ℚ) (40764100817465,41027712803770)⟩,⟨powerIntervalFromScaled (2034948867602428271/1000000000000000000:ℚ) (28147868327395,28189787650056), powerIntervalFromScaled (84671047699050771/40000000000000000:ℚ) (29811577776720,29858440282773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791)⟩,⟨powerIntervalFromScaled (1804057588881628271/1000000000000000000:ℚ) (23618902347782,23648110745614), powerIntervalFromScaled (75204816791134771/40000000000000000:ℚ) (25083295854728,25116487716510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (43091305292242,43381013479024), powerIntervalFromScaled (62799/32000:ℚ) (43482048354484,43776196199301)⟩,⟨powerIntervalFromScaled (2305399248668828271/1000000000000000000:ℚ) (33758540125063,33817652921400), powerIntervalFromScaled (95664981281174771/40000000000000000:ℚ) (35613296659796,35678401188379)⟩⟩])

private theorem firstRRRRLLLChecked : firstRRRRLLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def firstRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (40764100817465,41027712803770), powerIntervalFromScaled (98126804969/51394944000:ℚ) (40953462811610,41219175645025)⟩,⟨powerIntervalFromScaled (516070234026274597/250000000000000000:ℚ) (28740799719581,28784464904858), powerIntervalFromScaled (1059600215500820263/500000000000000000:ℚ) (29861322320701,29908334726944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38596445164624,38836303896640)⟩,⟨powerIntervalFromScaled (457546991831749597/250000000000000000:ℚ) (24118858188580,24149412250220), powerIntervalFromScaled (940456628081570263/500000000000000000:ℚ) (25098704727973,25131939173580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (43482048354484,43776196199301), powerIntervalFromScaled (50343/25600:ℚ) (43678136020971,43974517979562)⟩,⟨powerIntervalFromScaled (584018922451749597/250000000000000000:ℚ) (34414841442511,34476057998107), powerIntervalFromScaled (1197367332227670263/500000000000000000:ℚ) (35680776418398,35746101610563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (98126804969/51394944000:ℚ) (40953462811610,41219175645025), powerIntervalFromScaled (49167597703/25697472000:ℚ) (41143299932372,41411122960428)⟩,⟨powerIntervalFromScaled (41495517717084743/20000000000000000:ℚ) (28953888374970,28998185319778), powerIntervalFromScaled (1064984178408066839/500000000000000000:ℚ) (30082590358443,30130270979154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38596445164624,38836303896640), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849)⟩,⟨powerIntervalFromScaled (36781482423112743/20000000000000000:ℚ) (24289624492833,24320641622496), powerIntervalFromScaled (945022179929116839/500000000000000000:ℚ) (25276382479914,25310108937566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50343/25600:ℚ) (43678136020971,43974517979562), powerIntervalFromScaled (126117/64000:ℚ) (43874701347703,44173326961376)⟩,⟨powerIntervalFromScaled (46944864135806743/20000000000000000:ℚ) (34654744281195,34716734364607), powerIntervalFromScaled (1203094378455466839/500000000000000000:ℚ) (35929637930834,35995778506611)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609)⟩ ![
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (41143299932372,41411122960428), powerIntervalFromScaled (98543585843/51394944000:ℚ) (41333612361216,41603554945296)⟩,⟨powerIntervalFromScaled (2085274929645068679/1000000000000000000:ℚ) (29167553195744,29212485879272), powerIntervalFromScaled (535185211398680017/250000000000000000:ℚ) (30304463855750,30352816876423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38944259652989,39187892527836)⟩,⟨powerIntervalFromScaled (1847959065096468679/1000000000000000000:ℚ) (24460744653442,24492227547144), powerIntervalFromScaled (474793650962180017/250000000000000000:ℚ) (25454435840338,25488657156835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (43874701347703,44173326961376), powerIntervalFromScaled (252753/128000:ℚ) (44071744511807,44372623335445)⟩,⟨powerIntervalFromScaled (2358415071178168679/1000000000000000000:ℚ) (34895262566758,34958030567486), powerIntervalFromScaled (604411921152405017/250000000000000000:ℚ) (36179146365009,36246106940504)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (98543585843/51394944000:ℚ) (41333612361216,41603554945296), powerIntervalFromScaled (2468799407/1284873600:ℚ) (41524400279293,41796471794612)⟩,⟨powerIntervalFromScaled (2095778051704756541/1000000000000000000:ℚ) (29381793085202,29427365485052), powerIntervalFromScaled (268939735059082379/125000000000000000:ℚ) (30526941712472,30575971317245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38944259652989,39187892527836), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744)⟩,⟨powerIntervalFromScaled (1856842780882056541/1000000000000000000:ℚ) (24632217177348,24664168525619), powerIntervalFromScaled (238537996073232379/125000000000000000:ℚ) (25632863290100,25667582306771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (44071744511807,44372623335445), powerIntervalFromScaled (31659/16000:ℚ) (44269265690110,44572407292155)⟩,⟨powerIntervalFromScaled (2369591266763856541/1000000000000000000:ℚ) (35136395212452,35199945518312), powerIntervalFromScaled (303638928778369879/125000000000000000:ℚ) (36429300630309,36497085820188)⟩⟩]))

private theorem firstRRRRLLRChecked : firstRRRRLLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def firstRRRRLL : SmallRowFastTree := .split firstRRRRLLL firstRRRRLLR

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLLChecked firstRRRRLLRChecked

private def firstRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (41524400279293,41796471794612), powerIntervalFromScaled (98960366717/51394944000:ℚ) (41715663867439,41989873703024)⟩,⟨powerIntervalFromScaled (2106285236349163287/1000000000000000000:ℚ) (29596606953049,29642823045236), powerIntervalFromScaled (2162299444680153797/1000000000000000000:ℚ) (30750022834813,30799733206466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432)⟩,⟨powerIntervalFromScaled (1865725250338663287/1000000000000000000:ℚ) (24804040578338,24836463066227), powerIntervalFromScaled (1917432434620953797/1000000000000000000:ℚ) (25811663316852,25846882869553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (44269265690110,44572407292155), powerIntervalFromScaled (253791/128000:ℚ) (44467265059144,44772679021576)⟩,⟨powerIntervalFromScaled (2380771777430863287/1000000000000000000:ℚ) (35378141137379,35442478134501), powerIntervalFromScaled (2440579976535353797/1000000000000000000:ℚ) (36680099641934,36748714059422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (98960366717/51394944000:ℚ) (41715663867439,41989873703024), powerIntervalFromScaled (49584378577/25697472000:ℚ) (41907403306179,42183760864850)⟩,⟨powerIntervalFromScaled (2116796467981622763/1000000000000000000:ℚ) (29811993715319,29858857474266), powerIntervalFromScaled (271635690192616801/125000000000000000:ℚ) (30973706135250,31024101455200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482)⟩,⟨powerIntervalFromScaled (1874606455385122763/1000000000000000000:ℚ) (24976213376967,25009109684038), powerIntervalFromScaled (240819997825516801/125000000000000000:ℚ) (25990834414961,26026557334072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (44467265059144,44772679021576), powerIntervalFromScaled (25431/12800:ℚ) (44665742795141,44973438713462)⟩,⟨powerIntervalFromScaled (2391956587152122763/1000000000000000000:ℚ) (35620499266432,35685627339260), powerIntervalFromScaled (306506663300266801/125000000000000000:ℚ) (36931542320816,37000990577692)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (41907403306179,42183760864850), powerIntervalFromScaled (99377147591/51394944000:ℚ) (42099618775726,42378133474074)⟩,⟨powerIntervalFromScaled (2127311731093227341/1000000000000000000:ℚ) (30027952294319,30075467692856), powerIntervalFromScaled (272984511808869447/125000000000000000:ℚ) (31197990532451,31249074980746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200)⟩,⟨powerIntervalFromScaled (1883486378033227341/1000000000000000000:ℚ) (25148734100507,25182106900845), powerIntervalFromScaled (241960824160444447/125000000000000000:ℚ) (26170375085438,26206604195865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (44665742795141,44973438713462), powerIntervalFromScaled (254829/128000:ℚ) (44864699074040,45174686557252)⟩,⟨powerIntervalFromScaled (2403145679989427341/1000000000000000000:ℚ) (35863468530243,35929392061528), powerIntervalFromScaled (307941425348594447/125000000000000000:ℚ) (37183627593560,37253914300153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (99377147591/51394944000:ℚ) (42099618775726,42378133474074), powerIntervalFromScaled (24896384507/12848736000:ℚ) (42292310455980,42572991724351)⟩,⟨powerIntervalFromScaled (2137831010260698077/1000000000000000000:ℚ) (30244481618531,30292652627894), powerIntervalFromScaled (109733557348933557/50000000000000000:ℚ) (31422874951221,31474652706542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614)⟩,⟨powerIntervalFromScaled (1892365000385198077/1000000000000000000:ℚ) (25321601282847,25355453245053), powerIntervalFromScaled (97240612375248557/50000000000000000:ℚ) (26350283835879,26387021957054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (44864699074040,45174686557252), powerIntervalFromScaled (63837/32000:ℚ) (45064134071487,45376422742075)⟩,⟨powerIntervalFromScaled (2414339040092098077/1000000000000000000:ℚ) (36107047865102,36173771235905), powerIntervalFromScaled (123750712437553557/50000000000000000:ℚ) (37436354392405,37507484157593)⟩⟩]))

private theorem firstRRRRLRLChecked : firstRRRRLRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (42292310455980,42572991724351), powerIntervalFromScaled (19958785693/10278988800:ℚ) (42485478526537,42768335809009)⟩,⟨powerIntervalFromScaled (1074177145073311509/500000000000000000:ℚ) (30461580622565,30510411212391), powerIntervalFromScaled (1102735331331658497/500000000000000000:ℚ) (31648358322423,31700833562076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478)⟩,⟨powerIntervalFromScaled (950621152317311509/500000000000000000:ℚ) (25494813464450,25529147251644), powerIntervalFromScaled (976968463105108497/500000000000000000:ℚ) (26530559180381,26567809126258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (45064134071487,45376422742075), powerIntervalFromScaled (255867/128000:ℚ) (45264047962832,45578647456745)⟩,⟨powerIntervalFromScaled (1212768325848661509/500000000000000000:ℚ) (36351236212930,36418763802615), powerIntervalFromScaled (1243250913718458497/500000000000000000:ℚ) (37689721655134,37761699086337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (19958785693/10278988800:ℚ) (42485478526537,42768335809009), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42679123166681,42964165921047)⟩,⟨powerIntervalFromScaled (2158881555497989053/1000000000000000000:ℚ) (30679248247070,30728742385397), powerIntervalFromScaled (2216274625214260011/1000000000000000000:ℚ) (31874439582908,31927616482821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270)⟩,⟨powerIntervalFromScaled (1910118273063889053/1000000000000000000:ℚ) (25668369192252,25703187462076), powerIntervalFromScaled (1963060610436560011/1000000000000000000:ℚ) (26711199639476,26748964218534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (45264047962832,45578647456745), powerIntervalFromScaled (128193/64000:ℚ) (45464440923134,45781360889768)⟩,⟨powerIntervalFromScaled (2436738499127489053/1000000000000000000:ℚ) (36596032521172,36664368707406), powerIntervalFromScaled (2497994122086360011/1000000000000000000:ℚ) (37943728325037,38016558028215)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42679123166681,42964165921047), powerIntervalFromScaled (100210709339/51394944000:ℚ) (42873244555391,43160482253138)⟩,⟨powerIntervalFromScaled (2169412791146058527/1000000000000000000:ℚ) (30897483438685,30947645091948), powerIntervalFromScaled (111354150920525433/50000000000000000:ℚ) (32101117675452,32155000410174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196)⟩,⟨powerIntervalFromScaled (1918992888045058527/1000000000000000000:ℚ) (25842267019628,25877572424242), powerIntervalFromScaled (98609164065815433/50000000000000000:ℚ) (26892203740075,26930485755314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (45464440923134,45781360889768), powerIntervalFromScaled (51381/25600:ℚ) (45665313127163,45984563229339)⟩,⟨powerIntervalFromScaled (2447944566791358527/1000000000000000000:ℚ) (36841435742784,36910584901536), powerIntervalFromScaled (125474555801530433/50000000000000000:ℚ) (38198373350848,38272059930498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (100210709339/51394944000:ℚ) (42873244555391,43160482253138), powerIntervalFromScaled (784524217/401523000:ℚ) (43067842871340,43357284997631)⟩,⟨powerIntervalFromScaled (217994798200492663/100000000000000000:ℚ) (31116285149950,31167118282980), powerIntervalFromScaled (2237895826119447009/1000000000000000000:ℚ) (32328391548684,32382984291380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190)⟩,⟨powerIntervalFromScaled (192786613203782663/100000000000000000:ℚ) (26016505506297,26052300692385), powerIntervalFromScaled (1981304920075347009/1000000000000000000:ℚ) (27073570015388,27112372264331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (45665313127163,45984563229339), powerIntervalFromScaled (16089/8000:ℚ) (45866664749396,46188254663344)⟩,⟨powerIntervalFromScaled (245915483918212663/100000000000000000:ℚ) (37087444836149,37157411341686), powerIntervalFromScaled (2520992792690747009/1000000000000000000:ℚ) (38453655686676,38528203745829)⟩⟩]))

private theorem firstRRRRLRRChecked : firstRRRRLRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split firstRRRRLRL firstRRRRLRR

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRRLRLChecked firstRRRRLRRChecked

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388)⟩ ![
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (43067842871340,43357284997631), powerIntervalFromScaled (100627490213/51394944000:ℚ) (43262918292897,43554574346549)⟩,⟨powerIntervalFromScaled (547621778267827157/250000000000000000:ℚ) (31335652339258,31387160915279), powerIntervalFromScaled (1124356516148148209/500000000000000000:ℚ) (32556260157026,32611567079473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914)⟩,⟨powerIntervalFromScaled (484184496897377157/250000000000000000:ℚ) (26191083218273,26227370827038), powerIntervalFromScaled (995212754016398209/500000000000000000:ℚ) (27255297004868,27294622279559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (45866664749396,46188254663344), powerIntervalFromScaled (257943/128000:ℚ) (46068495964023,46392435379365)⟩,⟨powerIntervalFromScaled (617592325219227157/250000000000000000:ℚ) (37334058765028,37404846989915), powerIntervalFromScaled (1266249567788948209/500000000000000000:ℚ) (38709574291976,38784988432192)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (100627490213/51394944000:ℚ) (43262918292897,43554574346549), powerIntervalFromScaled (2016717613/1027898880:ℚ) (43458470998126,43752350491595)⟩,⟨powerIntervalFromScaled (550257542355874851/250000000000000000:ℚ) (31555583970778,31607771951405), powerIntervalFromScaled (1129767310491624771/500000000000000000:ℚ) (32784722460624,32840747733209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759)⟩,⟨powerIntervalFromScaled (486402109333474851/250000000000000000:ℚ) (26365998727791,26402781394961), powerIntervalFromScaled (999772513299824771/500000000000000000:ℚ) (27437383254136,27477234341140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (46068495964023,46392435379365), powerIntervalFromScaled (129231/64000:ℚ) (46270806944947,46597105564675)⟩,⟨powerIntervalFromScaled (620396984134024851/250000000000000000:ℚ) (37581276498503,37652890813597), powerIntervalFromScaled (1272005064145624771/500000000000000000:ℚ) (38966128131462,39042412952829)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324)⟩ ![
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (43458470998126,43752350491595), powerIntervalFromScaled (101044271087/51394944000:ℚ) (43654501164792,43950613624150)⟩,⟨powerIntervalFromScaled (552894284055149211/250000000000000000:ℚ) (31776079014392,31828950359631), powerIntervalFromScaled (283795072038616503/125000000000000000:ℚ) (33013777425289,33070525217006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848)⟩,⟨powerIntervalFromScaled (488619365997674211/250000000000000000:ℚ) (26541250613245,26578530969072), powerIntervalFromScaled (251082932159841503/125000000000000000:ℚ) (27619827314932,27660206995335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (46270806944947,46597105564675), powerIntervalFromScaled (258981/128000:ℚ) (46473597865783,46802265406243)⟩,⟨powerIntervalFromScaled (623202682725674211/250000000000000000:ℚ) (37829097010927,37901541785379), powerIntervalFromScaled (319440719314779003/125000000000000000:ℚ) (39223316175076,39300476276204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (101044271087/51394944000:ℚ) (43654501164792,43950613624150), powerIntervalFromScaled (25313165381/12848736000:ℚ) (43851008970357,44149363935274)⟩,⟨powerIntervalFromScaled (1111063999351156227/500000000000000000:ℚ) (31997136445644,32050695113887), powerIntervalFromScaled (570297720621815509/250000000000000000:ℚ) (33243424022433,33300898500877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035)⟩,⟨powerIntervalFromScaled (981672525182406227/500000000000000000:ℚ) (26716837459132,26754618128391), powerIntervalFromScaled (504445195415840509/250000000000000000:ℚ) (27802627745045,27843538794453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (46473597865783,46802265406243), powerIntervalFromScaled (519/256:ℚ) (46676868899860,47007915090733)⟩,⟨powerIntervalFromScaled (1252018834400706227/500000000000000000:ℚ) (38077519281860,38150798883112), powerIntervalFromScaled (641761499508290509/250000000000000000:ℚ) (39481137397924,39559177375945)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569)⟩ ![
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (43851008970357,44149363935274), powerIntervalFromScaled (101461051961/51394944000:ℚ) (44047994591983,44348601615709)⟩,⟨powerIntervalFromScaled (2232682742187556439/1000000000000000000:ℚ) (32218755245660,32273005193686), powerIntervalFromScaled (2292025523816848127/1000000000000000000:ℚ) (33473661229002,33531866560371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907)⟩,⟨powerIntervalFromScaled (1972211179345056439/1000000000000000000:ℚ) (26892757855970,26931041457963), powerIntervalFromScaled (2026896981436648127/1000000000000000000:ℚ) (27985783108248,28027228296788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (46676868899860,47007915090733), powerIntervalFromScaled (260019/128000:ℚ) (46880620220224,47214054804508)⟩,⟨powerIntervalFromScaled (2515268735137856439/1000000000000000000:ℚ) (38326542296023,38400661089803), powerIntervalFromScaled (2578570842696748127/1000000000000000000:ℚ) (39739590780226,39818515230787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (101461051961/51394944000:ℚ) (44047994591983,44348601615709), powerIntervalFromScaled (50834721199/25697472000:ℚ) (44245458206533,44548326855879)⟩,⟨powerIntervalFromScaled (2243241352074286627/1000000000000000000:ℚ) (32440934401100,32495879584070), powerIntervalFromScaled (2302864484680312609/1000000000000000000:ℚ) (33704488027424,33763428376513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783)⟩,⟨powerIntervalFromScaled (1981075833904686627/1000000000000000000:ℚ) (27069010400268,27107799548823), powerIntervalFromScaled (2036012038370712609/1000000000000000000:ℚ) (28169291974242,28211274066560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (46880620220224,47214054804508), powerIntervalFromScaled (130269/64000:ℚ) (47084851999636,47420684733628)⟩,⟨powerIntervalFromScaled (2526503914898386627/1000000000000000000:ℚ) (38576165043249,38651127393575), powerIntervalFromScaled (2590100272455212609/1000000000000000000:ℚ) (39998675307263,40078488824526)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713)⟩ ![
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (44245458206533,44548326855879), powerIntervalFromScaled (20375566567/10278988800:ℚ) (44443399990575,44748539845891)⟩,⟨powerIntervalFromScaled (2253803813838029703/1000000000000000000:ℚ) (32663672904084,32719317275541), powerIntervalFromScaled (2313707749543263867/1000000000000000000:ℚ) (33935903405542,33995582935736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720)⟩,⟨powerIntervalFromScaled (1989938997099029703/1000000000000000000:ℚ) (27245593694431,27284890997904), powerIntervalFromScaled (2045125934326163867/1000000000000000000:ℚ) (28353152918599,28395674673862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (47084851999636,47420684733628), powerIntervalFromScaled (261057/128000:ℚ) (47289564410576,47627805063854)⟩,⟨powerIntervalFromScaled (2537743193148329703/1000000000000000000:ℚ) (38826386518412,38902196787584), powerIntervalFromScaled (2601634271339563867/1000000000000000000:ℚ) (40258389969324,40339097145962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (20375566567/10278988800:ℚ) (44443399990575,44748539845891), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44641820120376,44949240775538)⟩,⟨powerIntervalFromScaled (566092528258154879/250000000000000000:ℚ) (32886969752157,32943317264023), powerIntervalFromScaled (2324555302954370821/1000000000000000000:ℚ) (34167906356568,34228329229847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506)⟩,⟨powerIntervalFromScaled (499700163016579879/250000000000000000:ℚ) (27422506346731,27462314408007), powerIntervalFromScaled (2054238651251170821/1000000000000000000:ℚ) (28537364522701,28580428694594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (47289564410576,47627805063854), powerIntervalFromScaled (32697/16000:ℚ) (47494757625239,47835415980647)⟩,⟨powerIntervalFromScaled (637246638758179879/250000000000000000:ℚ) (39077205721407,39153868270008), powerIntervalFromScaled (2613172823465270821/1000000000000000000:ℚ) (40518733761668,40600339188863)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024)⟩ ![
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44641820120376,44949240775538), powerIntervalFromScaled (102294613709/51394944000:ℚ) (44840718771913,45150429834297)⟩,⟨powerIntervalFromScaled (284367529410988193/125000000000000000:ℚ) (33110823948201,33167878550775), powerIntervalFromScaled (2335407129543471391/1000000000000000000:ℚ) (34400495879007,34461666255936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669)⟩,⟨powerIntervalFromScaled (250957597753250693/125000000000000000:ℚ) (27599746971230,27640068387723), powerIntervalFromScaled (2063350171180671391/1000000000000000000:ℚ) (28721925373682,28765534710409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (47494757625239,47835415980647), powerIntervalFromScaled (52419/25600:ℚ) (47700431815545,48043517669167)⟩,⟨powerIntervalFromScaled (320029248221775693/125000000000000000:ℚ) (39328621657067,39406140843963), powerIntervalFromScaled (2624715913030471391/1000000000000000000:ℚ) (40779705684451,40862213951886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (102294613709/51394944000:ℚ) (44840718771913,45150429834297), powerIntervalFromScaled (51251502073/25697472000:ℚ) (45040096120863,45352107211333)⟩,⟨powerIntervalFromScaled (2285514166310063511/1000000000000000000:ℚ) (33335234500394,33393000142353), powerIntervalFromScaled (234626321402163419/100000000000000000:ℚ) (34633670976611,34695593016343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474)⟩,⟨powerIntervalFromScaled (2016519370278063511/1000000000000000000:ℚ) (27777314187721,27818151551375), powerIntervalFromScaled (207246047623573419/100000000000000000:ℚ) (28906834064371,28950991308656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (47700431815545,48043517669167), powerIntervalFromScaled (131307/64000:ℚ) (47906587153130,48252110314280)⟩,⟨powerIntervalFromScaled (2571485470673263511/1000000000000000000:ℚ) (39580633335136,39659013517470), powerIntervalFromScaled (263626352431633419/100000000000000000:ℚ) (41041304742696,41124720438560)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676)⟩ ![
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (45040096120863,45352107211333), powerIntervalFromScaled (102711394583/51394944000:ℚ) (45239952342615,45554273095499)⟩,⟨powerIntervalFromScaled (574022972970177039/250000000000000000:ℚ) (33560200422155,33618681050549), powerIntervalFromScaled (2357123541180369141/1000000000000000000:ℚ) (34867430658326,34930108518593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922)⟩,⟨powerIntervalFromScaled (506344100050877039/250000000000000000:ℚ) (27955206621697,27996562518990), powerIntervalFromScaled (2081569548622669141/1000000000000000000:ℚ) (29092089193234,29136797082320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (47906587153130,48252110314280), powerIntervalFromScaled (263133/128000:ℚ) (48113223809353,48461194100555)⟩,⟨powerIntervalFromScaled (645685248776852039/250000000000000000:ℚ) (39833239770214,39912485303406), powerIntervalFromScaled (2647815641685969141/1000000000000000000:ℚ) (41303529946241,41387857657219)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (45239952342615,45554273095499), powerIntervalFromScaled (5145989251/2569747200:ℚ) (45440287612261,45756927675337)⟩,⟨powerIntervalFromScaled (1153336698928200849/500000000000000000:ℚ) (33785720732086,33844920292336), powerIntervalFromScaled (94719523835633013/40000000000000000:ℚ) (35101773938232,35165211775346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755)⟩,⟨powerIntervalFromScaled (1017115927631000849/500000000000000000:ℚ) (28133422904259,28175299916200), powerIntervalFromScaled (83627094825305013/40000000000000000:ℚ) (29277689364327,29322950629976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (48113223809353,48461194100555), powerIntervalFromScaled (65913/32000:ℚ) (48320341955296,48670769212264)⟩,⟨powerIntervalFromScaled (1297000272265100849/500000000000000000:ℚ) (40086439981703,40166555219450), powerIntervalFromScaled (106374889983341013/40000000000000000:ℚ) (41566380309685,41651624620960)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961)⟩ ![
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (45440287612261,45756927675337), powerIntervalFromScaled (103128175457/51394944000:ℚ) (45641102104607,45960071139081)⟩,⟨powerIntervalFromScaled (2317258670167189991/1000000000000000000:ℚ) (34011794453900,34071716889800), powerIntervalFromScaled (2378856863103188829/1000000000000000000:ℚ) (35336699835490,35400901804340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456)⟩,⟨powerIntervalFromScaled (2043085718992189991/1000000000000000000:ℚ) (28311961672083,28354362374217), powerIntervalFromScaled (2099783924640688829/1000000000000000000:ℚ) (29463633187234,29509450555728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (48320341955296,48670769212264), powerIntervalFromScaled (264171/128000:ℚ) (48527941761764,48880835833387)⟩,⟨powerIntervalFromScaled (2605264104470689991/1000000000000000000:ℚ) (40340232993763,40421222288034), powerIntervalFromScaled (2670933332533788829/1000000000000000000:ℚ) (41829854852350,41916020347595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (45641102104607,45960071139081), powerIntervalFromScaled (51668282947/25697472000:ℚ) (45842395994165,46163703674654)⟩,⟨powerIntervalFromScaled (465569538963517951/200000000000000000:ℚ) (34238420616405,34299069870117), powerIntervalFromScaled (2389729827845818901/1000000000000000000:ℚ) (35572207374286,35637177628334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247)⟩,⟨powerIntervalFromScaled (410387595002257951/200000000000000000:ℚ) (28490821567369,28533748529776), powerIntervalFromScaled (2108889193105118901/1000000000000000000:ℚ) (29649919277017,29696295469155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (48527941761764,48880835833387), powerIntervalFromScaled (26469/12800:ℚ) (48736023399286,49091394147609)⟩,⟨powerIntervalFromScaled (523306332106657951/200000000000000000:ℚ) (40594617835275,40676485536312), powerIntervalFromScaled (2682498875141318901/1000000000000000000:ℚ) (42093952598225,42181043859607)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (45842395994165,46163703674654), powerIntervalFromScaled (103544956331/51394944000:ℚ) (46044169455159,46367825469673)⟩,⟨powerIntervalFromScaled (2338440457884097041/1000000000000000000:ℚ) (34465598253409,34526978265461), powerIntervalFromScaled (2400606975224507491/1000000000000000000:ℚ) (35808295583776,35874038275055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094)⟩,⟨powerIntervalFromScaled (2060788607013497041/1000000000000000000:ℚ) (28670001237770,28713457025067), powerIntervalFromScaled (2117993158566607491/1000000000000000000:ℚ) (29836546254158,29883483985260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (48736023399286,49091394147609), powerIntervalFromScaled (265209/128000:ℚ) (48944587038119,49302444338325)⟩,⟨powerIntervalFromScaled (2627803198396197041/1000000000000000000:ℚ) (40849593539772,40932343996089), powerIntervalFromScaled (2694068862089707491/1000000000000000000:ℚ) (42358672575927,42446694184098)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (46044169455159,46367825469673), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46246422661527,46572436711448)⟩,⟨powerIntervalFromScaled (1174518472757837231/500000000000000000:ℚ) (34693326403691,34755441112976), powerIntervalFromScaled (2411488290422379251/1000000000000000000:ℚ) (36044963498049,36111482777160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1034818799385137231/500000000000000000:ℚ) (28849499336359,28893486507700), powerIntervalFromScaled (2127095803648079251/1000000000000000000:ℚ) (30023512744519,30071014724424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (48944587038119,49302444338325), powerIntervalFromScaled (519/250:ℚ) (49153632848242,49513986588638)⟩,⟨powerIntervalFromScaled (1319539351905837231/500000000000000000:ℚ) (41105159145420,41188796703797), powerIntervalFromScaled (2705643278141379251/1000000000000000000:ℚ) (42624013818659,42712970352756)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (521147697316,528225605441)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1535490146331,1548683961643)⟩,⟨powerIntervalFromScaled (185253576159110057/500000000000000000:ℚ) (2349615884193,2354507426413), powerIntervalFromScaled (651939333665597333/1000000000000000000:ℚ) (5357733678938,5362536757759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235)⟩,⟨powerIntervalFromScaled (206200371179510057/500000000000000000:ℚ) (2747011421704,2752112696559), powerIntervalFromScaled (678792703011597333/1000000000000000000:ℚ) (5682669235931,5687282750470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (521147697316,528225605441), powerIntervalFromScaled (1557/4000:ℚ) (1266486837367,1278493117114)⟩,⟨powerIntervalFromScaled (198763118385560057/500000000000000000:ℚ) (2603686194087,2608722027947), powerIntervalFromScaled (672703339078397333/1000000000000000000:ℚ) (5608459340924,5613118554871)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1535490146331,1548683961643), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2062431627947,2077352739397)⟩,⟨powerIntervalFromScaled (257592432795858537/500000000000000000:ℚ) (3800459216829,3805742464683), powerIntervalFromScaled (65428236262023311/100000000000000000:ℚ) (5385844907640,5390632680321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405)⟩,⟨powerIntervalFromScaled (282411209895458537/500000000000000000:ℚ) (4346203515421,4351406959270), powerIntervalFromScaled (69598099217363311/100000000000000000:ℚ) (5893785711925,5898261672370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1266486837367,1278493117114), powerIntervalFromScaled (3633/8000:ℚ) (1775064546174,1789132050368)⟩,⟨powerIntervalFromScaled (272003467247308537/500000000000000000:ℚ) (4114547371319,4119797479374), powerIntervalFromScaled (68118269351663311/100000000000000000:ℚ) (5711879290508,5716474434677)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2062431627947,2077352739397), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2357788835008,2373395864094)⟩,⟨powerIntervalFromScaled (568646134483095661/1000000000000000000:ℚ) (4389189534083,4394382340128), powerIntervalFromScaled (639222530688933969/1000000000000000000:ℚ) (5205969860428,5210851887639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544)⟩,⟨powerIntervalFromScaled (622228068838095661/1000000000000000000:ℚ) (5005310980928,5010287611751), powerIntervalFromScaled (688700027096133969/1000000000000000000:ℚ) (5804061169264,5808596939186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1775064546174,1789132050368), powerIntervalFromScaled (1557/3200:ℚ) (2064588999459,2079515791439)⟩,⟨powerIntervalFromScaled (598034141748595661/1000000000000000000:ℚ) (4723965341632,4729055060946), powerIntervalFromScaled (667959238866233969/1000000000000000000:ℚ) (5550856946571,5555550662373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2357788835008,2373395864094), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627)⟩,⟨powerIntervalFromScaled (574585358610704321/1000000000000000000:ℚ) (4456221160457,4461396174274), powerIntervalFromScaled (644776240031602759/1000000000000000000:ℚ) (5272079769822,5276928176097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (632156553222304321/1000000000000000000:ℚ) (5122238574162,5127161452425), powerIntervalFromScaled (698219967881802759/1000000000000000000:ℚ) (5921463865158,5925920978651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2064588999459,2079515791439), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (604307592992104321/1000000000000000000:ℚ) (4796425547946,4801488385268), powerIntervalFromScaled (674096223586502759/1000000000000000000:ℚ) (5625407083110,5630055983907)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3013524666221,3030075184672)⟩,⟨powerIntervalFromScaled (71978580757611771/125000000000000000:ℚ) (4470293611731,4475464705723), powerIntervalFromScaled (161413691528389257/250000000000000000:ℚ) (5282561522271,5287404488275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818)⟩,⟨powerIntervalFromScaled (79678973668286771/125000000000000000:ℚ) (5184709345292,5189601929461), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (8823/16000:ℚ) (2715669342342,2731881936348)⟩,⟨powerIntervalFromScaled (75705996361661771/125000000000000000:ℚ) (4811952218338,4817009090193), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3013524666221,3030075184672), powerIntervalFromScaled (122032029239/205579776000:ℚ) (3191175166337,3207862238077)⟩,⟨powerIntervalFromScaled (295355364894349461/500000000000000000:ℚ) (4639817962675,4644936895941), powerIntervalFromScaled (627129337811819179/1000000000000000000:ℚ) (5062927023865,5067877652457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2555547051632,2571517205608)⟩,⟨powerIntervalFromScaled (327172616517799461/500000000000000000:ℚ) (5386599852369,5391387211086), powerIntervalFromScaled (688646179831919179/1000000000000000000:ℚ) (5803399214424,5807935418239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2715669342342,2731881936348), powerIntervalFromScaled (3633/6400:ℚ) (2893657183977,2910088683238)⟩,⟨powerIntervalFromScaled (310244042636299461/500000000000000000:ℚ) (4984906832883,4989892444455), powerIntervalFromScaled (656914870199719179/1000000000000000000:ℚ) (5417484376775,5422254670424)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (122032029239/205579776000:ℚ) (3191175166337,3207862238077), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3374368150082,3391148713666)⟩,⟨powerIntervalFromScaled (587783768585999567/1000000000000000000:ℚ) (4606319923098,4611449878674), powerIntervalFromScaled (312049982880415701/500000000000000000:ℚ) (5027291270981,5032258093769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2555547051632,2571517205608), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382)⟩,⟨powerIntervalFromScaled (653459581814399567/1000000000000000000:ℚ) (5375968065779,5380761240303), powerIntervalFromScaled (343831388615665701/500000000000000000:ℚ) (5791314233225,5795858339365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/6400:ℚ) (2893657183977,2910088683238), powerIntervalFromScaled (4671/8000:ℚ) (3077801010121,3094406317438)⟩,⟨powerIntervalFromScaled (617458008208799567/1000000000000000000:ℚ) (4949436867076,4954437804912), powerIntervalFromScaled (326925881998415701/500000000000000000:ℚ) (5380675195924,5385465799270)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3374368150082,3391148713666), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3757488658209,3774320577648)⟩,⟨powerIntervalFromScaled (112850821808967449/200000000000000000:ℚ) (4339825958075,4345030928339), powerIntervalFromScaled (39588541088148651/62500000000000000:ℚ) (5137139411611,5142055162786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246)⟩,⟨powerIntervalFromScaled (126808307417007449/200000000000000000:ℚ) (5144533712764,5149445904195), powerIntervalFromScaled (43689751125348651/62500000000000000:ℚ) (5931561988209,5936012179297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3077801010121,3094406317438), powerIntervalFromScaled (9861/16000:ℚ) (3464688046869,3481497823418)⟩,⟨powerIntervalFromScaled (118707276893567449/200000000000000000:ℚ) (4672228900717,4677336838913), powerIntervalFromScaled (41442085712904901/62500000000000000:ℚ) (5491729080785,5496457319857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3757488658209,3774320577648), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4163095080558,4179787037507)⟩,⟨powerIntervalFromScaled (137863906048396751/250000000000000000:ℚ) (4196985197754,4202220792815), powerIntervalFromScaled (19385070303875529/31250000000000000:ℚ) (4982963508798,4987949969466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249)⟩,⟨powerIntervalFromScaled (156347999754846751/250000000000000000:ℚ) (5042480309958,5047440274472), powerIntervalFromScaled (10782586705964327/15625000000000000:ℚ) (5821101822288,5825626385260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3464688046869,3481497823418), powerIntervalFromScaled (519/800:ℚ) (3876586171123,3893396807830)⟩,⟨powerIntervalFromScaled (145023661790321751/250000000000000000:ℚ) (4518685293060,4523842423646), powerIntervalFromScaled (20300072214313029/31250000000000000:ℚ) (5329740638830,5334558749097)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4163095080558,4179787037507), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5042562063833,5058351549936)⟩,⟨powerIntervalFromScaled (97787730448078207/200000000000000000:ℚ) (3521360631644,3526642117205), powerIntervalFromScaled (623090540750716351/1000000000000000000:ℚ) (5015434582994,5020406713641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445)⟩,⟨powerIntervalFromScaled (114255830617898207/200000000000000000:ℚ) (4418867039356,4424052148056), powerIntervalFromScaled (697037504450216351/1000000000000000000:ℚ) (5906841204960,5911308298682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3876586171123,3893396807830), powerIntervalFromScaled (5709/8000:ℚ) (4776386065488,4792528697651)⟩,⟨powerIntervalFromScaled (103104187493778207/200000000000000000:ℚ) (3804076152159,3809359224831), powerIntervalFromScaled (651741431694216351/1000000000000000000:ℚ) (5355361407147,5360165767964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5042562063833,5058351549936), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084)⟩,⟨powerIntervalFromScaled (217769976765270491/500000000000000000:ℚ) (2974709184943,2979892542991), powerIntervalFromScaled (569273831954785881/1000000000000000000:ℚ) (4396258781248,4401449779832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063)⟩,⟨powerIntervalFromScaled (263208879316320491/500000000000000000:ℚ) (3921935982211,3927210671132), powerIntervalFromScaled (651701240002685881/1000000000000000000:ℚ) (5354879665467,5359684286438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4776386065488,4792528697651), powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354)⟩,⟨powerIntervalFromScaled (229506703951770491/500000000000000000:ℚ) (3211436915175,3216679068440), powerIntervalFromScaled (595891431789285881/1000000000000000000:ℚ) (4699296005070,4704394513638)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263130394975812769/500000000000000000:ℚ) (3920230198747,3925505045649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (308655278190212769/500000000000000000:ℚ) (4947712834923,4952714508422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (274892553861162769/500000000000000000:ℚ) (4178452175724,4183691237687)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17221530983629,17264525844403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5987625844403/10000000000000:ℚ) (4732361256515,4737447942287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (434529073097/1000000000000:ℚ) (2964643216095,2969823489011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (519/400:ℚ) (17643066010601,17689075381827)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6412175381827/10000000000000:ℚ) (5229687710821,5234557813853)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17221530983629,17264525844403), powerIntervalFromScaled (12041662493/8565824000:ℚ) (21011628912226,21083314885997)⟩,⟨powerIntervalFromScaled (92309381119378207/200000000000000000:ℚ) (3237325842419,3242572870735), powerIntervalFromScaled (926481526937785881/1000000000000000000:ℚ) (8945904774198,8947335745687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983)⟩,⟨powerIntervalFromScaled (59686769685538207/200000000000000000:ℚ) (1713770658219,1718116789565), powerIntervalFromScaled (742977988136385881/1000000000000000000:ℚ) (6483217655446,6487253286870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17643066010601,17689075381827), powerIntervalFromScaled (5709/4000:ℚ) (21717514125538,21794911665960)⟩,⟨powerIntervalFromScaled (100740081658818207/200000000000000000:ℚ) (3677511954883,3682798186748), powerIntervalFromScaled (997641204934085881/1000000000000000000:ℚ) (9965610511481,9965659806987)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (21011628912226,21083314885997), powerIntervalFromScaled (75400312139/51394944000:ℚ) (23060408034384,23148961624189)⟩,⟨powerIntervalFromScaled (157493811606447449/200000000000000000:ℚ) (7057228597156,7060761365182), powerIntervalFromScaled (32987102436369279/31250000000000000:ℚ) (10819870643667,10821096731111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21143581854294,21216327281345)⟩,⟨powerIntervalFromScaled (121077448713147449/200000000000000000:ℚ) (4808930768887,4813988807249), powerIntervalFromScaled (26947620114981779/31250000000000000:ℚ) (8056778081791,8059278166608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21717514125538,21794911665960), powerIntervalFromScaled (11937/8000:ℚ) (23927391247131,24023340840489)⟩,⟨powerIntervalFromScaled (171611515872687449/200000000000000000:ℚ) (7998699518357,8001264701709), powerIntervalFromScaled (35719537487306779/31250000000000000:ℚ) (12149693025952,12153095437480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (23060408034384,23148961624189), powerIntervalFromScaled (1963766233/1284873600:ℚ) (25212740458260,25319921040056)⟩,⟨powerIntervalFromScaled (116187120995811771/125000000000000000:ℚ) (8988409073475,8989785656974), powerIntervalFromScaled (609914793200065701/500000000000000000:ℚ) (13356884580176,13362445123386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21143581854294,21216327281345), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (92226793744686771/125000000000000000:ℚ) (6417595969092,6421684560475), powerIntervalFromScaled (508363442410915701/500000000000000000:ℚ) (10244574987198,10244930953444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23927391247131,24023340840489), powerIntervalFromScaled (1557/1000:ℚ) (26253618821724,26370117293348)⟩,⟨powerIntervalFromScaled (127024411155149271/125000000000000000:ℚ) (10236773709859,10237118190845), powerIntervalFromScaled (662424605864665701/500000000000000000:ℚ) (15064343832259,15073222446981)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (25212740458260,25319921040056), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27469392137511,27597015543048)⟩,⟨powerIntervalFromScaled (1071879766718495661/1000000000000000000:ℚ) (11063980539742,11065589290646), powerIntervalFromScaled (1384876677837202759/1000000000000000000:ℚ) (16068760611610,16079723603028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206)⟩,⟨powerIntervalFromScaled (870522392105495661/1000000000000000000:ℚ) (8168758731939,8171131609637), powerIntervalFromScaled (1171857977153002759/1000000000000000000:ℚ) (12598671250810,12602857002382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (26253618821724,26370117293348), powerIntervalFromScaled (519/320:ℚ) (28697091824232,28836202135206)⟩,⟨powerIntervalFromScaled (1175967603064895661/1000000000000000000:ℚ) (12663080166635,12667380203533), powerIntervalFromScaled (1508795337053002759/1000000000000000000:ℚ) (18205252021481,18220943146270)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27469392137511,27597015543048), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28637070228669,28775613210308)⟩,⟨powerIntervalFromScaled (1257301675968056299/1000000000000000000:ℚ) (13958721946293,13965418074978), powerIntervalFromScaled (143001269828413311/100000000000000000:ℚ) (16837257444080,16849876653104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26477042479922,26595566192361)⟩,⟨powerIntervalFromScaled (1046198081315656299/1000000000000000000:ℚ) (10679970342960,10680980688787), powerIntervalFromScaled (121200799648943311/100000000000000000:ℚ) (13232315391870,13237645713142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28697091824232,28836202135206), powerIntervalFromScaled (26469/16000:ℚ) (29963066752351,30114276755461)⟩,⟨powerIntervalFromScaled (1380071644640156299/1000000000000000000:ℚ) (15987614099474,15998405257372), powerIntervalFromScaled (156387905279943311/100000000000000000:ℚ) (19181404582686,19199379015217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28637070228669,28775613210308), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29831104224613,29981041233022)⟩,⟨powerIntervalFromScaled (665623581199158537/500000000000000000:ℚ) (15170427707353,15179522019074), powerIntervalFromScaled (151034849746285211/100000000000000000:ℚ) (18232556336177,18248310320976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26477042479922,26595566192361), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474)⟩,⟨powerIntervalFromScaled (557622193761808537/500000000000000000:ℚ) (11721959174279,11724637532772), powerIntervalFromScaled (128733951730805211/100000000000000000:ℚ) (14447119826040,14454765056040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29963066752351,30114276755461), powerIntervalFromScaled (6747/4000:ℚ) (31258675140061,31422524551284)⟩,⟨powerIntervalFromScaled (731923407383258537/500000000000000000:ℚ) (17420652344117,17434562735981), powerIntervalFromScaled (165449682928905211/100000000000000000:ℚ) (20821566485702,20843536920323)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29831104224613,29981041233022), powerIntervalFromScaled (11523532303/6852659200:ℚ) (31051583175558,31213395309670)⟩,⟨powerIntervalFromScaled (1405225244413459881/1000000000000000000:ℚ) (16413826714147,16425526966590), powerIntervalFromScaled (1590777639776997333/1000000000000000000:ℚ) (19663852149927,19682981745441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716)⟩,⟨powerIntervalFromScaled (1184306277152759881/1000000000000000000:ℚ) (12794085564662,12798619507368), powerIntervalFromScaled (1362746384281597333/1000000000000000000:ℚ) (15696100409573,15706279183977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (31258675140061,31422524551284), powerIntervalFromScaled (27507/16000:ℚ) (32584020750455,32761057055985)⟩,⟨powerIntervalFromScaled (1547982335958259881/1000000000000000000:ℚ) (18898056474022,18915360588674), powerIntervalFromScaled (1745543814408497333/1000000000000000000:ℚ) (22511343685809,22537625841048)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (31051583175558,31213395309670), powerIntervalFromScaled (88001660863/51394944000:ℚ) (32298594786184,32472769710241)⟩,⟨powerIntervalFromScaled (1479221858746774001/1000000000000000000:ℚ) (17687811420630,17702322552581), powerIntervalFromScaled (1671284087588060869/1000000000000000000:ℚ) (21130010865436,21152754045543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501)⟩,⟨powerIntervalFromScaled (1253369951002174001/1000000000000000000:ℚ) (13895185121451,13901759571073), powerIntervalFromScaled (1438212830614060869/1000000000000000000:ℚ) (16978078146622,16991006393543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32584020750455,32761057055985), powerIntervalFromScaled (14013/8000:ℚ) (33939205722874,34129984078650)⟩,⟨powerIntervalFromScaled (1632465616236474001/1000000000000000000:ℚ) (20418935784875,20439907435434), powerIntervalFromScaled (1837005524428960869/1000000000000000000:ℚ) (24249838298168,24280747384243)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (32298594786184,32472769710241), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32932077389621,33112618612330)⟩,⟨powerIntervalFromScaled (1578905708463684909/1000000000000000000:ℚ) (19450456556950,19469073072738), powerIntervalFromScaled (421797201515430251/250000000000000000:ℚ) (21423547933119,21447032540875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30599255735899,30756640383982)⟩,⟨powerIntervalFromScaled (1348104367273284909/1000000000000000000:ℚ) (15451049990285,15460720016556), powerIntervalFromScaled (362897745806730251/250000000000000000:ℚ) (17208608376675,17222046160420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33939205722874,34129984078650), powerIntervalFromScaled (56571/32000:ℚ) (34628019458074,34825879392538)⟩,⟨powerIntervalFromScaled (1742966802132684909/1000000000000000000:ℚ) (22462950159291,22489106219623), powerIntervalFromScaled (464628721020630251/250000000000000000:ℚ) (24664533897921,24696573727019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32932077389621,33112618612330), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33572225459945,33759257323025)⟩,⟨powerIntervalFromScaled (404142987137579767/250000000000000000:ℚ) (20130006469958,20150268429700), powerIntervalFromScaled (431702940731211213/250000000000000000:ℚ) (22160321043758,22185691991042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30599255735899,30756640383982), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109)⟩,⟨powerIntervalFromScaled (345822445794529767/250000000000000000:ℚ) (16041947186763,16052853333372), powerIntervalFromScaled (372170760058311213/250000000000000000:ℚ) (17852842494155,17867727630295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (34628019458074,34825879392538), powerIntervalFromScaled (5709/3200:ℚ) (35324330628256,35529413762592)⟩,⟨powerIntervalFromScaled (446541538848904767/250000000000000000:ℚ) (23278482568986,23306783417584), powerIntervalFromScaled (475956851720386213/250000000000000000:ℚ) (25545323006107,25579797615968)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33572225459945,33759257323025), powerIntervalFromScaled (72291530999/41115955200:ℚ) (34219049601177,34412697244764)⟩,⟨powerIntervalFromScaled (827118695653836927/500000000000000000:ℚ) (20816810812134,20838769383682), powerIntervalFromScaled (1766443791806042107/1000000000000000000:ℚ) (22905026155874,22932339641006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458)⟩,⟨powerIntervalFromScaled (709235185187386927/500000000000000000:ℚ) (16639665515331,16651853964148), powerIntervalFromScaled (1525779866675442107/1000000000000000000:ℚ) (18504532879287,18520916211634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (35324330628256,35529413762592), powerIntervalFromScaled (57609/32000:ℚ) (36028151568334,36240600455544)⟩,⟨powerIntervalFromScaled (914723954069386927/500000000000000000:ℚ) (24104653426220,24135169047088), powerIntervalFromScaled (1949234112884042107/1000000000000000000:ℚ) (26437598058978,26474583855018)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (34219049601177,34412697244764), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34872560341159,35072949699065)⟩,⟨powerIntervalFromScaled (845950254300110057/500000000000000000:ℚ) (21510750409017,21534456396968), powerIntervalFromScaled (1806083216518606491/1000000000000000000:ℚ) (23657541428966,23686853286431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643)⟩,⟨powerIntervalFromScaled (726822315153810057/500000000000000000:ℚ) (17244082697544,17257599286177), powerIntervalFromScaled (1562879817276406491/1000000000000000000:ℚ) (19163554990003,19181487016677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (36028151568334,36240600455544), powerIntervalFromScaled (3633/2000:ℚ) (36739494521607,36959452640789)⟩,⟨powerIntervalFromScaled (936405352657960057/500000000000000000:ℚ) (24941370505572,24974170786628), powerIntervalFromScaled (1994733510691006491/1000000000000000000:ℚ) (27341266027484,27380839337901)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34872560341159,35072949699065), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35532768132754,35740025927798)⟩,⟨powerIntervalFromScaled (1729559809455775209/1000000000000000000:ℚ) (22211708772061,22237212617173), powerIntervalFromScaled (1845728401941301391/1000000000000000000:ℚ) (24417747653098,24449113352413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711)⟩,⟨powerIntervalFromScaled (1488811101106575209/1000000000000000000:ℚ) (17855079549298,17869969770349), powerIntervalFromScaled (1599981287332601391/1000000000000000000:ℚ) (19829787287787,19849318159970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36739494521607,36959452640789), powerIntervalFromScaled (58647/32000:ℚ) (37458371641257,37685983391965)⟩,⟨powerIntervalFromScaled (1916253227500575209/1000000000000000000:ℚ) (25788544181201,25823698912975), powerIntervalFromScaled (2040324148358001391/1000000000000000000:ℚ) (28256236422662,28298473496614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35532768132754,35740025927798), powerIntervalFromScaled (185454333269/102789888000:ℚ) (36199683355027,36413937094427)⟩,⟨powerIntervalFromScaled (883606919250367077/500000000000000000:ℚ) (22919571962753,22946923741456), powerIntervalFromScaled (188537775227048169/100000000000000000:ℚ) (25185528119023,25219002763716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502)⟩,⟨powerIntervalFromScaled (761984178017567077/500000000000000000:ℚ) (18472539807512,18488848807957), powerIntervalFromScaled (163708271097798169/100000000000000000:ℚ) (20503111074220,20524290595049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (37458371641257,37685983391965), powerIntervalFromScaled (29583/16000:ℚ) (38184794991809,38420205688500)⟩,⟨powerIntervalFromScaled (979887094675517077/500000000000000000:ℚ) (26646087287661,26683666162089), powerIntervalFromScaled (208600461167778169/100000000000000000:ℚ) (29182421162795,29227398168698)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (36199683355027,36413937094427), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36535659476228,36753459246894)⟩,⟨powerIntervalFromScaled (227433512405216471/125000000000000000:ℚ) (23913356553885,23943355667906), powerIntervalFromScaled (1890906205544335531/1000000000000000000:ℚ) (25293173002330,25326946048386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502), powerIntervalFromScaled (721427214449/411159552000:ℚ) (34065679703978,34257753500383)⟩,⟨powerIntervalFromScaled (196715240847766471/125000000000000000:ℚ) (19357508348661,19375902436454), powerIntervalFromScaled (1641335630893235531/1000000000000000000:ℚ) (20580742990552,20602114664471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (38184794991809,38420205688500), powerIntervalFromScaled (118851/64000:ℚ) (38550840249946,38790205196956)⟩,⟨powerIntervalFromScaled (252247407864991471/125000000000000000:ℚ) (27806611454769,27847534103467), powerIntervalFromScaled (2094580800550535531/1000000000000000000:ℚ) (29357347063797,29402846354097)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36535659476228,36753459246894), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36873316314389,37094694285220)⟩,⟨powerIntervalFromScaled (459614696652676909/250000000000000000:ℚ) (24277787367286,24308772342166), powerIntervalFromScaled (1910561258665526737/1000000000000000000:ℚ) (25677040751395,25711883272448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (34065679703978,34257753500383), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982)⟩,⟨powerIntervalFromScaled (397865202346426909/250000000000000000:ℚ) (19676154180603,19695313456737), powerIntervalFromScaled (1659714108841726737/1000000000000000000:ℚ) (20917274987428,20939484500181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118851/64000:ℚ) (38550840249946,38790205196956), powerIntervalFromScaled (11937/6400:ℚ) (38918776550553,39162132417108)⟩,⟨powerIntervalFromScaled (509994215995626909/250000000000000000:ℚ) (28249231068748,28291447583820), powerIntervalFromScaled (2117305071854326737/1000000000000000000:ℚ) (29822427982950,29869323174809)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36873316314389,37094694285220), powerIntervalFromScaled (751268344619/411159552000:ℚ) (37212655146641,37437643583320)⟩,⟨powerIntervalFromScaled (928723790628368249/500000000000000000:ℚ) (24643904614379,24675887954949), powerIntervalFromScaled (1930216258549190491/1000000000000000000:ℚ) (26062714948555,26098640311390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34717610255046,34916395951337)⟩,⟨powerIntervalFromScaled (804598415332518249/500000000000000000:ℚ) (19996374170895,20016309909191), powerIntervalFromScaled (1678091495350890491/1000000000000000000:ℚ) (21255492787137,21278552199843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (38918776550553,39162132417108), powerIntervalFromScaled (119889/64000:ℚ) (39288605377390,39535988945550)⟩,⟨powerIntervalFromScaled (1030996802436568249/500000000000000000:ℚ) (28694423454370,28737951445873), powerIntervalFromScaled (2140050794772190491/1000000000000000000:ℚ) (30290236041360,30338545873362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (37212655146641,37437643583320), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37553677245715,37782308510432)⟩,⟨powerIntervalFromScaled (117277144509404433/62500000000000000:ℚ) (25011694868661,25044689033797), powerIntervalFromScaled (48746775520394373/25000000000000000:ℚ) (26450181911306,26487203436923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34717610255046,34916395951337), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532)⟩,⟨powerIntervalFromScaled (101683113936935683/62500000000000000:ℚ) (20318154726316,20338878156932), powerIntervalFromScaled (42411690240644373/25000000000000000:ℚ) (21595382558093,21619303888315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (39288605377390,39535988945550), powerIntervalFromScaled (15051/8000:ℚ) (39660328208934,39911776373263)⟩,⟨powerIntervalFromScaled (130251833451585683/62500000000000000:ℚ) (29142178510675,29187035575867), powerIntervalFromScaled (54070445177471873/25000000000000000:ℚ) (30760761083312,30810504283429)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37553677245715,37782308510432), powerIntervalFromScaled (252523006327/137053184000:ℚ) (37896383879973,38128690431152)⟩,⟨powerIntervalFromScaled (236927351273895447/125000000000000000:ℚ) (25381144835935,25415162238545), powerIntervalFromScaled (984762681581839859/500000000000000000:ℚ) (26839428087985,26877559051562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732)⟩,⟨powerIntervalFromScaled (205582452579520447/125000000000000000:ℚ) (20641482401960,20663004711374), powerIntervalFromScaled (857421136460839859/500000000000000000:ℚ) (21936930614952,21961725836654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (39660328208934,39911776373263), powerIntervalFromScaled (120927/64000:ℚ) (40033946518424,40289496285661)⟩,⟨powerIntervalFromScaled (263260488314132947/125000000000000000:ℚ) (29592486262784,29638689986066), powerIntervalFromScaled (1092802974307289859/500000000000000000:ℚ) (31233993077606,31285188363120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (37896383879973,38128690431152), powerIntervalFromScaled (380359678081/205579776000:ℚ) (38240776313440,38476790705464)⟩,⟨powerIntervalFromScaled (957200454084697933/500000000000000000:ℚ) (25752241351296,25787294358310), powerIntervalFromScaled (1989179105326810239/1000000000000000000:ℚ) (27230440054792,27269693685643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220)⟩,⟨powerIntervalFromScaled (831193029869347933/500000000000000000:ℚ) (20966343897540,20988676228537), powerIntervalFromScaled (1733215308502410239/1000000000000000000:ℚ) (22280123414973,22305804458479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (40033946518424,40289496285661), powerIntervalFromScaled (60723/32000:ℚ) (40409461773901,40669150262629)⟩,⟨powerIntervalFromScaled (1064078586007247933/500000000000000000:ℚ) (30045336858858,30092904811717), powerIntervalFromScaled (2208415061043310239/1000000000000000000:ℚ) (31709922114525,31762588191941)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (38240776313440,38476790705464), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38586855805840,38826610688783)⟩,⟨powerIntervalFromScaled (1510453469319711/781250000000000:ℚ) (26124971376199,26161072308562), powerIntervalFromScaled (502208017258978127/250000000000000000:ℚ) (27623204512951,27663593994496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440)⟩,⟨powerIntervalFromScaled (10500681114153313/6250000000000000:ℚ) (21292726053795,21315879505455), powerIntervalFromScaled (437896635400403127/250000000000000000:ℚ) (22624947554547,22651526306506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (40409461773901,40669150262629), powerIntervalFromScaled (24393/12800:ℚ) (40786875438248,41050739878571)⟩,⟨powerIntervalFromScaled (13439056167345813/6250000000000000:ℚ) (30500720567100,30549670308056), powerIntervalFromScaled (557811247003678127/250000000000000000:ℚ) (32188538402943,32242693967911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38586855805840,38826610688783), powerIntervalFromScaled (63918335877/34263296000:ℚ) (38934623612623,39178151731983)⟩,⟨powerIntervalFromScaled (48808931108331059/25000000000000000:ℚ) (26499321995656,26536483128319), powerIntervalFromScaled (1014242038989767961/500000000000000000:ℚ) (28017708285952,28059246755680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027)⟩,⟨powerIntervalFromScaled (42445705399303559/25000000000000000:ℚ) (21620615849041,21644601476728), powerIntervalFromScaled (884977899691967961/500000000000000000:ℚ) (22971389765829,22998878069180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (40786875438248,41050739878571), powerIntervalFromScaled (30621/16000:ℚ) (41166188969232,41434266702451)⟩,⟨powerIntervalFromScaled (54308980189351059/25000000000000000:ℚ) (30958627772905,31008976847457), powerIntervalFromScaled (1127047787513167961/500000000000000000:ℚ) (32669832267527,32725496004766)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (38934623612623,39178151731983), powerIntervalFromScaled (154034073541/82231910400:ℚ) (39284080985005,39531415181433)⟩,⟨powerIntervalFromScaled (197133115722665571/100000000000000000:ℚ) (26875280415489,26913513977407), powerIntervalFromScaled (1024067478883067129/500000000000000000:ℚ) (28413938316870,28456638866309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852)⟩,⟨powerIntervalFromScaled (171554361437845571/100000000000000000:ℚ) (21950000395861,21974829211219), powerIntervalFromScaled (894161455454017129/500000000000000000:ℚ) (23319436913513,23347846567448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (41166188969232,41434266702451), powerIntervalFromScaled (123003/64000:ℚ) (41547403819541,41819732297833)⟩,⟨powerIntervalFromScaled (219448769288755571/100000000000000000:ℚ) (31419048976080,31470814916659), powerIntervalFromScaled (1138483334703067129/500000000000000000:ℚ) (33153794146010,33210984729233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (39284080985005,39531415181433), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39635229169990,39886402379030)⟩,⟨powerIntervalFromScaled (1990302019404690071/1000000000000000000:ℚ) (27252833959720,27292152133849), powerIntervalFromScaled (258473066985944777/125000000000000000:ℚ) (28811881665791,28855757340482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053)⟩,⟨powerIntervalFromScaled (1733255016724490071/1000000000000000000:ℚ) (22280866937888,22306549908833), powerIntervalFromScaled (225835963386232277/125000000000000000:ℚ) (23669075991692,23698418751634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (41547403819541,41819732297833), powerIntervalFromScaled (61761/32000:ℚ) (41930521436825,42207138222924)⟩,⟨powerIntervalFromScaled (2216634302858290071/1000000000000000000:ℚ) (31881974788176,31935175114090), powerIntervalFromScaled (287482265034619777/125000000000000000:ℚ) (33640414586579,33699150678417)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39635229169990,39886402379030), powerIntervalFromScaled (258823680689/137053184000:ℚ) (39988069410411,40243114662233)⟩,⟨powerIntervalFromScaled (1004634836289168967/500000000000000000:ℚ) (27631970067999,27672384991295), powerIntervalFromScaled (2087432641683662883/1000000000000000000:ℚ) (29211525507316,29256589306782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073)⟩,⟨powerIntervalFromScaled (875481133971668967/500000000000000000:ℚ) (22613202846727,22639750897444), powerIntervalFromScaled (1825050020667662883/1000000000000000000:ℚ) (24020294120857,24050581698425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (41930521436825,42207138222924), powerIntervalFromScaled (124041/64000:ℚ) (42315543263732,42596486030616)⟩,⟨powerIntervalFromScaled (1119399449630918967/500000000000000000:ℚ) (32347395929894,32402048147286), powerIntervalFromScaled (2322769778521962883/1000000000000000000:ℚ) (34129684245344,34189984497280)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793)⟩ ![
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (39988069410411,40243114662233), powerIntervalFromScaled (311218484263/164463820800:ℚ) (40165124438661,40422118127687)⟩,⟨powerIntervalFromScaled (2036415417250229183/1000000000000000000:ℚ) (28177421682422,28219427600319), powerIntervalFromScaled (1044567791333465059/500000000000000000:ℚ) (29246244634910,29291412026772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37563126768062,37791859178441)⟩,⟨powerIntervalFromScaled (1776846671734929183/1000000000000000000:ℚ) (23101775840450,23129608417390), powerIntervalFromScaled (913054843871165059/500000000000000000:ℚ) (24040611941338,24070954403819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (42315543263732,42596486030616), powerIntervalFromScaled (248601/128000:ℚ) (42508768705264,42791888624272)⟩,⟨powerIntervalFromScaled (2269162802582329183/1000000000000000000:ℚ) (32988410407465,33045078069598), powerIntervalFromScaled (1163056316162715059/500000000000000000:ℚ) (34201254521654,34261784430431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (40165124438661,40422118127687), powerIntervalFromScaled (48726336203/25697472000:ℚ) (40342602944954,40601553364095)⟩,⟨powerIntervalFromScaled (2045939462968393181/1000000000000000000:ℚ) (28369583016756,28412153080993), powerIntervalFromScaled (2098914953572030489/1000000000000000000:ℚ) (29445874022354,29491638205177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37563126768062,37791859178441), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695)⟩,⟨powerIntervalFromScaled (1785739695908493181/1000000000000000000:ℚ) (23270387258988,23298666612685), powerIntervalFromScaled (1835245533432030489/1000000000000000000:ℚ) (24216003750474,24246821029332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248601/128000:ℚ) (42508768705264,42791888624272), powerIntervalFromScaled (1557/800:ℚ) (42702470737950,42987777268524)⟩,⟨powerIntervalFromScaled (2280303889628693181/1000000000000000000:ℚ) (33224597406844,33282012224588), powerIntervalFromScaled (2337537344014930489/1000000000000000000:ℚ) (34446211267834,34507528833597)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180)⟩ ![
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (40342602944954,40601553364095), powerIntervalFromScaled (520797698559/274106368000:ℚ) (40520505083485,40781420537405)⟩,⟨powerIntervalFromScaled (102773132198294779/50000000000000000:ℚ) (28562135745002,28605272987562), powerIntervalFromScaled (527173458775807311/250000000000000000:ℚ) (29645918555320,29692282728261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37905879979630,38138288574961)⟩,⟨powerIntervalFromScaled (89731581090914779/50000000000000000:ℚ) (23439361640414,23468090499793), powerIntervalFromScaled (461095159714707311/250000000000000000:ℚ) (24391780429842,24423075404691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (42702470737950,42987777268524), powerIntervalFromScaled (249639/128000:ℚ) (42896649540730,43184152156005)⟩,⟨powerIntervalFromScaled (114572471163274779/50000000000000000:ℚ) (33461406500282,33519572873183), powerIntervalFromScaled (587241749240807311/250000000000000000:ℚ) (34691821604872,34753931452277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (40520505083485,40781420537405), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40698831008190,40961719813294)⟩,⟨powerIntervalFromScaled (2064984941001218233/1000000000000000000:ℚ) (28755078335328,28798785782425), powerIntervalFromScaled (52961805166920441/25000000000000000:ℚ) (29846376675248,29893344031720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37905879979630,38138288574961), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078)⟩,⟨powerIntervalFromScaled (1803522430615718233/1000000000000000000:ℚ) (23608697448943,23637878537443), powerIntervalFromScaled (46337874596380441/25000000000000000:ℚ) (24567940417941,24599715962929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (249639/128000:ℚ) (42896649540730,43184152156005), powerIntervalFromScaled (125079/64000:ℚ) (43091305292242,43381013479024)⟩,⟨powerIntervalFromScaled (2302599386725718233/1000000000000000000:ℚ) (33698836564498,33757758890435), powerIntervalFromScaled (59010039331245441/25000000000000000:ℚ) (34938084405979,35000991158267)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184)⟩ ![
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40698831008190,40961719813294), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40877580872755,41142451357168)⟩,⟨powerIntervalFromScaled (129656645933320719/62500000000000000:ℚ) (28948409262566,28992689934647), powerIntervalFromScaled (85130001912642771/40000000000000000:ℚ) (30047246830191,30094820557864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078), powerIntervalFromScaled (507204286141/274106368000:ℚ) (38250319025282,38486436362598)⟩,⟨powerIntervalFromScaled (113275756471945719/62500000000000000:ℚ) (23778393156107,23808029191681), powerIntervalFromScaled (74505941934362771/40000000000000000:ℚ) (24744482160525,24776741144330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (43091305292242,43381013479024), powerIntervalFromScaled (250677/128000:ℚ) (43286438170817,43578361429569)⟩,⟨powerIntervalFromScaled (144609610208645719/62500000000000000:ℚ) (33936886482479,33996569157660), powerIntervalFromScaled (94873642202246771/40000000000000000:ℚ) (35184998550569,35248706829561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40877580872755,41142451357168), powerIntervalFromScaled (26197401787/13705318400:ℚ) (41056754830608,41323615334166)⟩,⟨powerIntervalFromScaled (2084026806720128271/1000000000000000000:ℚ) (29142127008153,29186983919896), powerIntervalFromScaled (1069013669075256199/500000000000000000:ℚ) (30248527474754,30296710755553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (38250319025282,38486436362598), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791)⟩,⟨powerIntervalFromScaled (1821300621972828271/1000000000000000000:ℚ) (23948447240674,23978540935789), powerIntervalFromScaled (935890656206506199/500000000000000000:ℚ) (24921404110525,24954149396361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250677/128000:ℚ) (43286438170817,43578361429569), powerIntervalFromScaled (62799/32000:ℚ) (43482048354484,43776196199301)⟩,⟨powerIntervalFromScaled (2324912536526328271/1000000000000000000:ℚ) (34175555143386,34236002562345), powerIntervalFromScaled (1191642712332006199/500000000000000000:ℚ) (35432562924174,35497077350267)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (41056754830608,41323615334166), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41236353034927,41505211909156)⟩,⟨powerIntervalFromScaled (523386584354849597/250000000000000000:ℚ) (29336230060058,29381666220376), powerIntervalFromScaled (1073902028707370263/500000000000000000:ℚ) (30450217070025,30499013080127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38596445164624,38836303896640)⟩,⟨powerIntervalFromScaled (457546991831749597/250000000000000000:ℚ) (24118858188580,24149412250220), powerIntervalFromScaled (940456628081570263/500000000000000000:ℚ) (25098704727973,25131939173580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (43482048354484,43776196199301), powerIntervalFromScaled (50343/25600:ℚ) (43678136020971,43974517979562)⟩,⟨powerIntervalFromScaled (584018922451749597/250000000000000000:ℚ) (34414841442511,34476057998107), powerIntervalFromScaled (1197367332227670263/500000000000000000:ℚ) (35680776418398,35746101610563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41236353034927,41505211909156), powerIntervalFromScaled (789072390791/411159552000:ℚ) (41416375638640,41687241246740)⟩,⟨powerIntervalFromScaled (42061298163718743/20000000000000000:ℚ) (29530716912717,29576735324755), powerIntervalFromScaled (1078790092723666839/500000000000000000:ℚ) (30652314083503,30701725993341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38596445164624,38836303896640), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849)⟩,⟨powerIntervalFromScaled (36781482423112743/20000000000000000:ℚ) (24289624492833,24320641622496), powerIntervalFromScaled (945022179929116839/500000000000000000:ℚ) (25276382479914,25310108937566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50343/25600:ℚ) (43678136020971,43974517979562), powerIntervalFromScaled (126117/64000:ℚ) (43874701347703,44173326961376)⟩,⟨powerIntervalFromScaled (46944864135806743/20000000000000000:ℚ) (34654744281195,34716734364607), powerIntervalFromScaled (1203094378455466839/500000000000000000:ℚ) (35929637930834,35995778506611)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609)⟩ ![
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (41416375638640,41687241246740), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41596822794421,41869703511252)⟩,⟨powerIntervalFromScaled (2112582500271868679/1000000000000000000:ℚ) (29725586066973,29772189728111), powerIntervalFromScaled (541838925547580017/250000000000000000:ℚ) (30854816989045,30904847963301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38944259652989,39187892527836)⟩,⟨powerIntervalFromScaled (1847959065096468679/1000000000000000000:ℚ) (24460744653442,24492227547144), powerIntervalFromScaled (474793650962180017/250000000000000000:ℚ) (25454435840338,25488657156835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (43874701347703,44173326961376), powerIntervalFromScaled (252753/128000:ℚ) (44071744511807,44372623335445)⟩,⟨powerIntervalFromScaled (2358415071178168679/1000000000000000000:ℚ) (34895262566758,34958030567486), powerIntervalFromScaled (604411921152405017/250000000000000000:ℚ) (36179146365009,36246106940504)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41596822794421,41869703511252), powerIntervalFromScaled (198055681993/102789888000:ℚ) (41777694654697,42052598866762)⟩,⟨powerIntervalFromScaled (2122099095025256541/1000000000000000000:ℚ) (29920836030004,29968027931854), powerIntervalFromScaled (272141323460957379/125000000000000000:ℚ) (31057724266787,31108377464395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38944259652989,39187892527836), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744)⟩,⟨powerIntervalFromScaled (1856842780882056541/1000000000000000000:ℚ) (24632217177348,24664168525619), powerIntervalFromScaled (238537996073232379/125000000000000000:ℚ) (25632863290100,25667582306771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (44071744511807,44372623335445), powerIntervalFromScaled (31659/16000:ℚ) (44269265690110,44572407292155)⟩,⟨powerIntervalFromScaled (2369591266763856541/1000000000000000000:ℚ) (35136395212452,35199945518312), powerIntervalFromScaled (303638928778369879/125000000000000000:ℚ) (36429300630309,36497085820188)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (41777694654697,42052598866762), powerIntervalFromScaled (12700766345/6578552832:ℚ) (41958991371644,42235927477075)⟩,⟨powerIntervalFromScaled (2131614673889563287/1000000000000000000:ℚ) (30116465315265,30164248443676), powerIntervalFromScaled (2186904822085253797/1000000000000000000:ℚ) (31261034403103,31312312977247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432)⟩,⟨powerIntervalFromScaled (1865725250338663287/1000000000000000000:ℚ) (24804040578338,24836463066227), powerIntervalFromScaled (1917432434620953797/1000000000000000000:ℚ) (25811663316852,25846882869553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (44269265690110,44572407292155), powerIntervalFromScaled (253791/128000:ℚ) (44467265059144,44772679021576)⟩,⟨powerIntervalFromScaled (2380771777430863287/1000000000000000000:ℚ) (35378141137379,35442478134501), powerIntervalFromScaled (2440579976535353797/1000000000000000000:ℚ) (36680099641934,36748714059422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (41958991371644,42235927477075), powerIntervalFromScaled (265124355051/137053184000:ℚ) (42140713097191,42419689505732)⟩,⟨powerIntervalFromScaled (2141129218402122763/1000000000000000000:ℚ) (30312472442413,30360849777468), powerIntervalFromScaled (274584798203641801/125000000000000000:ℚ) (31464745890523,31516652988637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482)⟩,⟨powerIntervalFromScaled (1874606455385122763/1000000000000000000:ℚ) (24976213376967,25009109684038), powerIntervalFromScaled (240819997825516801/125000000000000000:ℚ) (25990834414961,26026557334072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (44467265059144,44772679021576), powerIntervalFromScaled (25431/12800:ℚ) (44665742795141,44973438713462)⟩,⟨powerIntervalFromScaled (2391956587152122763/1000000000000000000:ℚ) (35620499266432,35685627339260), powerIntervalFromScaled (306506663300266801/125000000000000000:ℚ) (36931542320816,37000990577692)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (42140713097191,42419689505732), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42322859983022,42603885116012)⟩,⟨powerIntervalFromScaled (2150642710194427341/1000000000000000000:ℚ) (30508855937268,30557830453287), powerIntervalFromScaled (275806407333094447/125000000000000000:ℚ) (31668857227678,31721395991443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200)⟩,⟨powerIntervalFromScaled (1883486378033227341/1000000000000000000:ℚ) (25148734100507,25182106900845), powerIntervalFromScaled (241960824160444447/125000000000000000:ℚ) (26170375085438,26206604195865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (44665742795141,44973438713462), powerIntervalFromScaled (254829/128000:ℚ) (44864699074040,45174686557252)⟩,⟨powerIntervalFromScaled (2403145679989427341/1000000000000000000:ℚ) (35863468530243,35929392061528), powerIntervalFromScaled (307941425348594447/125000000000000000:ℚ) (37183627593560,37253914300153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42322859983022,42603885116012), powerIntervalFromScaled (399261701167/205579776000:ℚ) (42505432180571,42788514470932)⟩,⟨powerIntervalFromScaled (2160155130990298077/1000000000000000000:ℚ) (30705614331732,30755188997271), powerIntervalFromScaled (110811171081838557/50000000000000000:ℚ) (31873366919251,31926540484597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614)⟩,⟨powerIntervalFromScaled (1892365000385198077/1000000000000000000:ℚ) (25321601282847,25355453245053), powerIntervalFromScaled (97240612375248557/50000000000000000:ℚ) (26350283835879,26387021957054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (44864699074040,45174686557252), powerIntervalFromScaled (63837/32000:ℚ) (45064134071487,45376422742075)⟩,⟨powerIntervalFromScaled (2414339040092098077/1000000000000000000:ℚ) (36107047865102,36173771235905), powerIntervalFromScaled (123750712437553557/50000000000000000:ℚ) (37436354392405,37507484157593)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (42505432180571,42788514470932), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42688429841029,42973577733248)⟩,⟨powerIntervalFromScaled (1084833231302861509/500000000000000000:ℚ) (30902746163742,30952923941594), powerIntervalFromScaled (1112997427543608497/500000000000000000:ℚ) (32078273475901,32132084973005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478)⟩,⟨powerIntervalFromScaled (950621152317311509/500000000000000000:ℚ) (25494813464450,25529147251644), powerIntervalFromScaled (976968463105108497/500000000000000000:ℚ) (26530559180381,26567809126258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (45064134071487,45376422742075), powerIntervalFromScaled (255867/128000:ℚ) (45264047962832,45578647456745)⟩,⟨powerIntervalFromScaled (1212768325848661509/500000000000000000:ℚ) (36351236212930,36418763802615), powerIntervalFromScaled (1243250913718458497/500000000000000000:ℚ) (37689721655134,37761699086337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42688429841029,42973577733248), powerIntervalFromScaled (9431455759/4837171200:ℚ) (42871853115344,43159075065456)⟩,⟨powerIntervalFromScaled (2179176686947189053/1000000000000000000:ℚ) (31100249977194,31151033824392), powerIntervalFromScaled (2235765539655160011/1000000000000000000:ℚ) (32283575414213,32338027967497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270)⟩,⟨powerIntervalFromScaled (1910118273063889053/1000000000000000000:ℚ) (25668369192252,25703187462076), powerIntervalFromScaled (1963060610436560011/1000000000000000000:ℚ) (26711199639476,26748964218534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (45264047962832,45578647456745), powerIntervalFromScaled (128193/64000:ℚ) (45464440923134,45781360889768)⟩,⟨powerIntervalFromScaled (2436738499127489053/1000000000000000000:ℚ) (36596032521172,36664368707406), powerIntervalFromScaled (2497994122086360011/1000000000000000000:ℚ) (37943728325037,38016558028215)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (42871853115344,43159075065456), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43055702154218,43345006629794)⟩,⟨powerIntervalFromScaled (2188685786012358527/1000000000000000000:ℚ) (31298124321918,31349517189731), powerIntervalFromScaled (112276772803805433/50000000000000000:ℚ) (32489271256648,32544367984781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196)⟩,⟨powerIntervalFromScaled (1918992888045058527/1000000000000000000:ℚ) (25842267019628,25877572424242), powerIntervalFromScaled (98609164065815433/50000000000000000:ℚ) (26892203740075,26930485755314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (45464440923134,45781360889768), powerIntervalFromScaled (51381/25600:ℚ) (45665313127163,45984563229339)⟩,⟨powerIntervalFromScaled (2447944566791358527/1000000000000000000:ℚ) (36841435742784,36910584901536), powerIntervalFromScaled (125474555801530433/50000000000000000:ℚ) (38198373350848,38272059930498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43055702154218,43345006629794), powerIntervalFromScaled (33534336529/17131648000:ℚ) (43239977108111,43531372588242)⟩,⟨powerIntervalFromScaled (219819374188762663/100000000000000000:ℚ) (31496367753581,31548372587519), powerIntervalFromScaled (2255304585180547009/1000000000000000000:ℚ) (32695359531472,32751103547368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190)⟩,⟨powerIntervalFromScaled (192786613203782663/100000000000000000:ℚ) (26016505506297,26052300692385), powerIntervalFromScaled (1981304920075347009/1000000000000000000:ℚ) (27073570015388,27112372264331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (45665313127163,45984563229339), powerIntervalFromScaled (16089/8000:ℚ) (45866664749396,46188254663344)⟩,⟨powerIntervalFromScaled (245915483918212663/100000000000000000:ℚ) (37087444836149,37157411341686), powerIntervalFromScaled (2520992792690747009/1000000000000000000:ℚ) (38453655686676,38528203745829)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388)⟩ ![
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (43239977108111,43531372588242), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43424678127242,43718173102521)⟩,⟨powerIntervalFromScaled (551925134187102157/250000000000000000:ℚ) (31694978833658,31747598573471), powerIntervalFromScaled (1132536453946748209/500000000000000000:ℚ) (32901838772712,32958233183530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914)⟩,⟨powerIntervalFromScaled (484184496897377157/250000000000000000:ℚ) (26191083218273,26227370827038), powerIntervalFromScaled (995212754016398209/500000000000000000:ℚ) (27255297004868,27294622279559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (45866664749396,46188254663344), powerIntervalFromScaled (257943/128000:ℚ) (46068495964023,46392435379365)⟩,⟨powerIntervalFromScaled (617592325219227157/250000000000000000:ℚ) (37334058765028,37404846989915), powerIntervalFromScaled (1266249567788948209/500000000000000000:ℚ) (38709574291976,38784988432192)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43424678127242,43718173102521), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43609805361589,43905408334097)⟩,⟨powerIntervalFromScaled (554301538214499851/250000000000000000:ℚ) (31893956129365,31947193709045), powerIntervalFromScaled (1137420202616724771/500000000000000000:ℚ) (33108707520090,33165755427233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759)⟩,⟨powerIntervalFromScaled (486402109333474851/250000000000000000:ℚ) (26365998727791,26402781394961), powerIntervalFromScaled (999772513299824771/500000000000000000:ℚ) (27437383254136,27477234341140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (46068495964023,46392435379365), powerIntervalFromScaled (129231/64000:ℚ) (46270806944947,46597105564675)⟩,⟨powerIntervalFromScaled (620396984134024851/250000000000000000:ℚ) (37581276498503,37652890813597), powerIntervalFromScaled (1272005064145624771/500000000000000000:ℚ) (38966128131462,39042412952829)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324)⟩ ![
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43609805361589,43905408334097), powerIntervalFromScaled (107939944329/54821273600:ℚ) (43795358960888,44093078444183)⟩,⟨powerIntervalFromScaled (556677643141724211/250000000000000000:ℚ) (32093298213610,32147156561391), powerIntervalFromScaled (285575882289029003/125000000000000000:ℚ) (33315964318989,33373668818104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848)⟩,⟨powerIntervalFromScaled (488619365997674211/250000000000000000:ℚ) (26541250613245,26578530969072), powerIntervalFromScaled (251082932159841503/125000000000000000:ℚ) (27619827314932,27660206995335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (46270806944947,46597105564675), powerIntervalFromScaled (258981/128000:ℚ) (46473597865783,46802265406243)⟩,⟨powerIntervalFromScaled (623202682725674211/250000000000000000:ℚ) (37829097010927,37901541785379), powerIntervalFromScaled (319440719314779003/125000000000000000:ℚ) (39223316175076,39300476276204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (43795358960888,44093078444183), powerIntervalFromScaled (405562375529/205579776000:ℚ) (43981339074640,44281183593733)⟩,⟨powerIntervalFromScaled (1118106889155956227/500000000000000000:ℚ) (32293003664933,32347485703291), powerIntervalFromScaled (573593212083290509/250000000000000000:ℚ) (33523607720374,33581971901352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035)⟩,⟨powerIntervalFromScaled (981672525182406227/500000000000000000:ℚ) (26716837459132,26754618128391), powerIntervalFromScaled (504445195415840509/250000000000000000:ℚ) (27802627745045,27843538794453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (46473597865783,46802265406243), powerIntervalFromScaled (519/256:ℚ) (46676868899860,47007915090733)⟩,⟨powerIntervalFromScaled (1252018834400706227/500000000000000000:ℚ) (38077519281860,38150798883112), powerIntervalFromScaled (641761499508290509/250000000000000000:ℚ) (39481137397924,39559177375945)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569)⟩ ![
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (43981339074640,44281183593733), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44167745852104,44469723943452)⟩,⟨powerIntervalFromScaled (2245715752615856439/1000000000000000000:ℚ) (32493071067461,32548179713118), powerIntervalFromScaled (2304137756591148127/1000000000000000000:ℚ) (33731636280761,33790663227736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907)⟩,⟨powerIntervalFromScaled (1972211179345056439/1000000000000000000:ℚ) (26892757855970,26931041457963), powerIntervalFromScaled (2026896981436648127/1000000000000000000:ℚ) (27985783108248,28027228296788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (46676868899860,47007915090733), powerIntervalFromScaled (260019/128000:ℚ) (46880620220224,47214054804508)⟩,⟨powerIntervalFromScaled (2515268735137856439/1000000000000000000:ℚ) (38326542296023,38400661089803), powerIntervalFromScaled (2578570842696748127/1000000000000000000:ℚ) (39739590780226,39818515230787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44167745852104,44469723943452), powerIntervalFromScaled (271425029413/137053184000:ℚ) (44354579442302,44658699653789)⟩,⟨powerIntervalFromScaled (2255216478086386627/1000000000000000000:ℚ) (32693499010854,32749237174776), powerIntervalFromScaled (2313901764471312609/1000000000000000000:ℚ) (33940048562151,33999741353499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783)⟩,⟨powerIntervalFromScaled (1981075833904686627/1000000000000000000:ℚ) (27069010400268,27107799548823), powerIntervalFromScaled (2036012038370712609/1000000000000000000:ℚ) (28169291974242,28211274066560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (46880620220224,47214054804508), powerIntervalFromScaled (130269/64000:ℚ) (47084851999636,47420684733628)⟩,⟨powerIntervalFromScaled (2526503914898386627/1000000000000000000:ℚ) (38576165043249,38651127393575), powerIntervalFromScaled (2590100272455212609/1000000000000000000:ℚ) (39998675307263,40078488824526)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713)⟩ ![
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (44354579442302,44658699653789), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44541839994021,44848110884944)⟩,⟨powerIntervalFromScaled (2264715937414929703/1000000000000000000:ℚ) (32894286090236,32950656677634), powerIntervalFromScaled (2323664853448563867/1000000000000000000:ℚ) (34148843131985,34209204840326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720)⟩,⟨powerIntervalFromScaled (1989938997099029703/1000000000000000000:ℚ) (27245593694431,27284890997904), powerIntervalFromScaled (2045125934326163867/1000000000000000000:ℚ) (28353152918599,28395674673862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (47084851999636,47420684733628), powerIntervalFromScaled (261057/128000:ℚ) (47289564410576,47627805063854)⟩,⟨powerIntervalFromScaled (2537743193148329703/1000000000000000000:ℚ) (38826386518412,38902196787584), powerIntervalFromScaled (2601634271339563867/1000000000000000000:ℚ) (40258389969324,40339097145962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44541839994021,44848110884944), powerIntervalFromScaled (40871271271/20557977600:ℚ) (44729527655811,45037957796864)⟩,⟨powerIntervalFromScaled (568553528344304879/250000000000000000:ℚ) (33095430906177,33152436816512), powerIntervalFromScaled (2333427005086970821/1000000000000000000:ℚ) (34358018563101,34419052255297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506)⟩,⟨powerIntervalFromScaled (499700163016579879/250000000000000000:ℚ) (27422506346731,27462314408007), powerIntervalFromScaled (2054238651251170821/1000000000000000000:ℚ) (28537364522701,28580428694594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (47289564410576,47627805063854), powerIntervalFromScaled (32697/16000:ℚ) (47494757625239,47835415980647)⟩,⟨powerIntervalFromScaled (637246638758179879/250000000000000000:ℚ) (39077205721407,39153868270008), powerIntervalFromScaled (2613172823465270821/1000000000000000000:ℚ) (40518733761668,40600339188863)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024)⟩ ![
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (44729527655811,45037957796864), powerIntervalFromScaled (546000396007/274106368000:ℚ) (44917642575986,45228240549247)⟩,⟨powerIntervalFromScaled (285463873603925693/125000000000000000:ℚ) (33296932064617,33354576191596), powerIntervalFromScaled (2343188201038471391/1000000000000000000:ℚ) (34567573433669,34629282170823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669)⟩,⟨powerIntervalFromScaled (250957597753250693/125000000000000000:ℚ) (27599746971230,27640068387723), powerIntervalFromScaled (2063350171180671391/1000000000000000000:ℚ) (28721925373682,28765534710409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (47494757625239,47835415980647), powerIntervalFromScaled (52419/25600:ℚ) (47700431815545,48043517669167)⟩,⟨powerIntervalFromScaled (320029248221775693/125000000000000000:ℚ) (39328621657067,39406140843963), powerIntervalFromScaled (2624715913030471391/1000000000000000000:ℚ) (40779705684451,40862213951886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (44917642575986,45228240549247), powerIntervalFromScaled (820575762601/411159552000:ℚ) (45106184902629,45418959301543)⟩,⟨powerIntervalFromScaled (2293206546717363511/1000000000000000000:ℚ) (33498788176816,33557073408395), powerIntervalFromScaled (235294842304263419/100000000000000000:ℚ) (34777506327154,34839893164613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474)⟩,⟨powerIntervalFromScaled (2016519370278063511/1000000000000000000:ℚ) (27777314187721,27818151551375), powerIntervalFromScaled (207246047623573419/100000000000000000:ℚ) (28906834064371,28950991308656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (47700431815545,48043517669167), powerIntervalFromScaled (131307/64000:ℚ) (47906587153130,48252110314280)⟩,⟨powerIntervalFromScaled (2571485470673263511/1000000000000000000:ℚ) (39580633335136,39659013517470), powerIntervalFromScaled (263626352431633419/100000000000000000:ℚ) (41041304742696,41124720438560)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676)⟩ ![
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (45106184902629,45418959301543), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45295154783586,45610114212951)⟩,⟨powerIntervalFromScaled (575675192514327039/250000000000000000:ℚ) (33700997859331,33759927077719), powerIntervalFromScaled (2362707652925569141/1000000000000000000:ℚ) (34987815832261,35050883819613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922)⟩,⟨powerIntervalFromScaled (506344100050877039/250000000000000000:ℚ) (27955206621697,27996562518990), powerIntervalFromScaled (2081569548622669141/1000000000000000000:ℚ) (29092089193234,29136797082320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (47906587153130,48252110314280), powerIntervalFromScaled (263133/128000:ℚ) (48113223809353,48461194100555)⟩,⟨powerIntervalFromScaled (645685248776852039/250000000000000000:ℚ) (39833239770214,39912485303406), powerIntervalFromScaled (2647815641685969141/1000000000000000000:ℚ) (41303529946241,41387857657219)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45295154783586,45610114212951), powerIntervalFromScaled (137287683297/68526592000:ℚ) (45484552366473,45801705442426)⟩,⟨powerIntervalFromScaled (1156096820976750849/500000000000000000:ℚ) (33903559733938,33963135815594), powerIntervalFromScaled (94898634903989013/40000000000000000:ℚ) (35198500542898,35262252723973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755)⟩,⟨powerIntervalFromScaled (1017115927631000849/500000000000000000:ℚ) (28133422904259,28175299916200), powerIntervalFromScaled (83627094825305013/40000000000000000:ℚ) (29277689364327,29322950629976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (48113223809353,48461194100555), powerIntervalFromScaled (65913/32000:ℚ) (48320341955296,48670769212264)⟩,⟨powerIntervalFromScaled (1297000272265100849/500000000000000000:ℚ) (40086439981703,40166555219450), powerIntervalFromScaled (106374889983341013/40000000000000000:ℚ) (41566380309685,41651624620960)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961)⟩ ![
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (45484552366473,45801705442426), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45674377798673,45993733148675)⟩,⟨powerIntervalFromScaled (2321685145588389991/1000000000000000000:ℚ) (34106472427599,34166698243235), powerIntervalFromScaled (2382223064062588829/1000000000000000000:ℚ) (35409559058116,35473998470987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456)⟩,⟨powerIntervalFromScaled (2043085718992189991/1000000000000000000:ℚ) (28311961672083,28354362374217), powerIntervalFromScaled (2099783924640688829/1000000000000000000:ℚ) (29463633187234,29509450555728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (48320341955296,48670769212264), powerIntervalFromScaled (264171/128000:ℚ) (48527941761764,48880835833387)⟩,⟨powerIntervalFromScaled (2605264104470689991/1000000000000000000:ℚ) (40340232993763,40421222288034), powerIntervalFromScaled (2670933332533788829/1000000000000000000:ℚ) (41829854852350,41916020347595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45674377798673,45993733148675), powerIntervalFromScaled (826876436963/411159552000:ℚ) (45864631227339,46186197490157)⟩,⟨powerIntervalFromScaled (466235052844837951/200000000000000000:ℚ) (34309734572421,34370612987002), powerIntervalFromScaled (2391979209396118901/1000000000000000000:ℚ) (35620989982069,35686119659050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247)⟩,⟨powerIntervalFromScaled (410387595002257951/200000000000000000:ℚ) (28490821567369,28533748529776), powerIntervalFromScaled (2108889193105118901/1000000000000000000:ℚ) (29649919277017,29696295469155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (48527941761764,48880835833387), powerIntervalFromScaled (26469/12800:ℚ) (48736023399286,49091394147609)⟩,⟨powerIntervalFromScaled (523306332106657951/200000000000000000:ℚ) (40594617835275,40676485536312), powerIntervalFromScaled (2682498875141318901/1000000000000000000:ℚ) (42093952598225,42181043859607)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (45864631227339,46186197490157), powerIntervalFromScaled (32488298257/16123904000:ℚ) (46055312799392,46379098625091)⟩,⟨powerIntervalFromScaled (2340663981201497041/1000000000000000000:ℚ) (34513344805594,34574878678343), powerIntervalFromScaled (2401734290766307491/1000000000000000000:ℚ) (35832791923971,35898614891618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094)⟩,⟨powerIntervalFromScaled (2060788607013497041/1000000000000000000:ℚ) (28670001237770,28713457025067), powerIntervalFromScaled (2117993158566607491/1000000000000000000:ℚ) (29836546254158,29883483985260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (48736023399286,49091394147609), powerIntervalFromScaled (265209/128000:ℚ) (48944587038119,49302444338325)⟩,⟨powerIntervalFromScaled (2627803198396197041/1000000000000000000:ℚ) (40849593539772,40932343996089), powerIntervalFromScaled (2694068862089707491/1000000000000000000:ℚ) (42358672575927,42446694184098)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (46055312799392,46379098625091), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46246422661527,46572436711448)⟩,⟨powerIntervalFromScaled (1175075639969487231/500000000000000000:ℚ) (34717301769354,34779493953749), powerIntervalFromScaled (2411488290422379251/1000000000000000000:ℚ) (36044963498049,36111482777160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1034818799385137231/500000000000000000:ℚ) (28849499336359,28893486507700), powerIntervalFromScaled (2127095803648079251/1000000000000000000:ℚ) (30023512744519,30071014724424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (48944587038119,49302444338325), powerIntervalFromScaled (519/250:ℚ) (49153632848242,49513986588638)⟩,⟨powerIntervalFromScaled (1319539351905837231/500000000000000000:ℚ) (41105159145420,41188796703797), powerIntervalFromScaled (2705643278141379251/1000000000000000000:ℚ) (42624013818659,42712970352756)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T0Pack4Fast.wy smallRowParametersB8T0Pack4Fast.wz smallRowParametersB8T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)],![(6484584173/6424368000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4741686273129/8000000000000:ℚ),(4219782273129/8000000000000:ℚ),(136487/500000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (334220379/1713164800:ℚ) (279005001699,283602236284)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (334220379/1713164800:ℚ) (279005001699,283602236284), powerIntervalFromScaled (16511195543/51394944000:ℚ) (831800717646,841299652418)⟩,⟨powerIntervalFromScaled (220622791620360057/500000000000000000:ℚ) (3031724377545,3036924291700), powerIntervalFromScaled (696917608640097333/1000000000000000000:ℚ) (5905359176143,5909827278480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235)⟩,⟨powerIntervalFromScaled (206200371179510057/500000000000000000:ℚ) (2747011421704,2752112696559), powerIntervalFromScaled (678792703011597333/1000000000000000000:ℚ) (5682669235931,5687282750470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293), powerIntervalFromScaled (1066432811/3212184000:ℚ) (893884597555,903795392965)⟩,⟨powerIntervalFromScaled (217498004593010057/500000000000000000:ℚ) (2969291457420,2974473161072), powerIntervalFromScaled (694627080340697333/1000000000000000000:ℚ) (5877068490695,5881555744147)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (16511195543/51394944000:ℚ) (831800717646,841299652418), powerIntervalFromScaled (13168991753/34263296000:ℚ) (1231811399250,1243646594263)⟩,⟨powerIntervalFromScaled (299277740052558537/500000000000000000:ℚ) (4729973727846,4735061278437), powerIntervalFromScaled (72465130548873311/100000000000000000:ℚ) (6251267825942,6255486316834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405)⟩,⟨powerIntervalFromScaled (282411209895458537/500000000000000000:ℚ) (4346203515421,4351406959270), powerIntervalFromScaled (69598099217363311/100000000000000000:ℚ) (5893785711925,5898261672370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (893884597555,903795392965), powerIntervalFromScaled (79676453/200761500:ℚ) (1321425054722,1333693520803)⟩,⟨powerIntervalFromScaled (294775393725558537/500000000000000000:ℚ) (4626533701669,4631657047711), powerIntervalFromScaled (71844291749783311/100000000000000000:ℚ) (6173296854024,6177574063047)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (13168991753/34263296000:ℚ) (1231811399250,1243646594263), powerIntervalFromScaled (85498534691/205579776000:ℚ) (1464072017448,1476973343759)⟩,⟨powerIntervalFromScaled (658288386516595661/1000000000000000000:ℚ) (5434015454344,5438776509929), powerIntervalFromScaled (722284553558633969/1000000000000000000:ℚ) (6221507563869,6225748632135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544)⟩,⟨powerIntervalFromScaled (622228068838095661/1000000000000000000:ℚ) (5005310980928,5010287611751), powerIntervalFromScaled (688700027096133969/1000000000000000000:ℚ) (5804061169264,5808596939186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1321425054722,1333693520803), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1569515364381,1582843127091)⟩,⟨powerIntervalFromScaled (647701408183395661/1000000000000000000:ℚ) (5307005516807,5311835679945), powerIntervalFromScaled (713323188011433969/1000000000000000000:ℚ) (6109230322878,6113554722162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (85498534691/205579776000:ℚ) (1464072017448,1476973343759), powerIntervalFromScaled (5748944929/12848736000:ℚ) (1718279292067,1732153911121)⟩,⟨powerIntervalFromScaled (670459512361304321/1000000000000000000:ℚ) (5581191713132,5585867365811), powerIntervalFromScaled (734147921787602759/1000000000000000000:ℚ) (6371129104708,6375254615514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (632156553222304321/1000000000000000000:ℚ) (5122238574162,5127161452425), powerIntervalFromScaled (698219967881802759/1000000000000000000:ℚ) (5921463865158,5925920978651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1569515364381,1582843127091), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (658151281528304321/1000000000000000000:ℚ) (5432364603596,5437126584973), powerIntervalFromScaled (723603587094302759/1000000000000000000:ℚ) (6238087985767,6242316500571)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (5748944929/12848736000:ℚ) (1718279292067,1732153911121), powerIntervalFromScaled (32822567679/68526592000:ℚ) (1994740415256,2009477985785)⟩,⟨powerIntervalFromScaled (84736045743699271/125000000000000000:ℚ) (5671628871454,5676249273293), powerIntervalFromScaled (185325224536664257/250000000000000000:ℚ) (6461881475990,6465934431793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818)⟩,⟨powerIntervalFromScaled (79678973668286771/125000000000000000:ℚ) (5184709345292,5189601929461), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2136070538695,2151179775473)⟩,⟨powerIntervalFromScaled (82964773372599271/125000000000000000:ℚ) (5499521108709,5504244850266), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (32822567679/68526592000:ℚ) (1994740415256,2009477985785), powerIntervalFromScaled (10495228721/20557977600:ℚ) (2293745484607,2309218943111)⟩,⟨powerIntervalFromScaled (340287529642649461/500000000000000000:ℚ) (5704448425078,5709048262933), powerIntervalFromScaled (371871720434465701/500000000000000000:ℚ) (6492963203104,6496990887880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382)⟩,⟨powerIntervalFromScaled (319028947729099461/500000000000000000:ℚ) (5192139657747,5197028566574), powerIntervalFromScaled (351690928896265701/500000000000000000:ℚ) (5985430128612,5989842976565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2136070538695,2151179775473), powerIntervalFromScaled (845802061/1606092000:ℚ) (2455168600771,2470963544447)⟩,⟨powerIntervalFromScaled (332200299575849461/500000000000000000:ℚ) (5507771241309,5512490203667), powerIntervalFromScaled (364805214262515701/500000000000000000:ℚ) (6313769958162,6317940371694)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (10495228721/20557977600:ℚ) (2293745484607,2309218943111), powerIntervalFromScaled (111436871383/205579776000:ℚ) (2615569494388,2631635754586)⟩,⟨powerIntervalFromScaled (135704518270207449/200000000000000000:ℚ) (5679370940671,5683986516010), powerIntervalFromScaled (46342432747367401/62500000000000000:ℚ) (6464145296452,6468196418884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246)⟩,⟨powerIntervalFromScaled (126808307417007449/200000000000000000:ℚ) (5144533712764,5149445904195), powerIntervalFromScaled (43689751125348651/62500000000000000:ℚ) (5931561988209,5936012179297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2455168600771,2470963544447), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2798541110764,2814862058116)⟩,⟨powerIntervalFromScaled (132039992199607449/200000000000000000:ℚ) (5457048720637,5461796784250), powerIntervalFromScaled (45333538271342401/62500000000000000:ℚ) (6259893417756,6264105326874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (111436871383/205579776000:ℚ) (2615569494388,2631635754586), powerIntervalFromScaled (9826787963/17131648000:ℚ) (2960473988118,2976974572107)⟩,⟨powerIntervalFromScaled (167934217683396751/250000000000000000:ℚ) (5596709416190,5601375737151), powerIntervalFromScaled (11476783845408077/15625000000000000:ℚ) (6375765965303,6379887813755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249)⟩,⟨powerIntervalFromScaled (156347999754846751/250000000000000000:ℚ) (5042480309958,5047440274472), powerIntervalFromScaled (10782586705964327/15625000000000000:ℚ) (5821101822288,5825626385260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2798541110764,2814862058116), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (162780174501371751/250000000000000000:ℚ) (5347922750715,5352731121666), powerIntervalFromScaled (11190890694820577/15625000000000000:ℚ) (6145416722624,6149714585486)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (9826787963/17131648000:ℚ) (2960473988118,2976974572107), powerIntervalFromScaled (65445311951/102789888000:ℚ) (3720511463144,3737346509320)⟩,⟨powerIntervalFromScaled (124207831260398207/200000000000000000:ℚ) (4991366204156,4996348985624), powerIntervalFromScaled (743352649994716351/1000000000000000000:ℚ) (6487987178873,6492018923789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445)⟩,⟨powerIntervalFromScaled (114255830617898207/200000000000000000:ℚ) (4418867039356,4424052148056), powerIntervalFromScaled (697037504450216351/1000000000000000000:ℚ) (5906841204960,5911308298682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (527096249/803046000:ℚ) (3977016660416,3993796346001)⟩,⟨powerIntervalFromScaled (119078834526778207/200000000000000000:ℚ) (4693576796520,4698677316234), powerIntervalFromScaled (722753503159916351/1000000000000000000:ℚ) (6227400731069,6231637344721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (65445311951/102789888000:ℚ) (3720511463144,3737346509320), powerIntervalFromScaled (17982474031/25697472000:ℚ) (4575729031325,4592093347823)⟩,⟨powerIntervalFromScaled (289578886528320491/500000000000000000:ℚ) (4508043761178,4513204026463), powerIntervalFromScaled (701478892023685881/1000000000000000000:ℚ) (5961823383919,5966252682831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063)⟩,⟨powerIntervalFromScaled (263208879316320491/500000000000000000:ℚ) (3921935982211,3927210671132), powerIntervalFromScaled (651701240002685881/1000000000000000000:ℚ) (5354879665467,5359684286438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (3977016660416,3993796346001), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (273943112970870491/500000000000000000:ℚ) (4157416976396,4162659830319), powerIntervalFromScaled (675828372296485881/1000000000000000000:ℚ) (5646505196510,5651141156188)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (17982474031/25697472000:ℚ) (4575729031325,4592093347823), powerIntervalFromScaled (2038921517/2141456000:ℚ) (8981193726925,8985601428309)⟩,⟨powerIntervalFromScaled (174213850616631759/1000000000000000000:ℚ) (781547663338,784413556971), powerIntervalFromScaled (335058548433862769/500000000000000000:ℚ) (5577034258315,5581712400611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (308655278190212769/500000000000000000:ℚ) (4947712834923,4952714508422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (319404634979762769/500000000000000000:ℚ) (5201061008528,5205945484323)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2038921517/2141456000:ℚ) (8981193726925,8985601428309), powerIntervalFromScaled (30951642377/25697472000:ℚ) (15001316986685,15029250427725)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150094017109/400000000000:ℚ) (2393479518544,2398398677931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (434529073097/1000000000000:ℚ) (2964643216095,2969823489011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (593439889017/1250000000000:ℚ) (3373315494098,3378583301389)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (30951642377/25697472000:ℚ) (15001316986685,15029250427725), powerIntervalFromScaled (22795956309/17131648000:ℚ) (18640085845971,18693408427988)⟩,⟨powerIntervalFromScaled (47905101180498207/200000000000000000:ℚ) (1243514178361,1247242054811), powerIntervalFromScaled (687490881136885881/1000000000000000000:ℚ) (5789202624986,5793748108187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983)⟩,⟨powerIntervalFromScaled (59686769685538207/200000000000000000:ℚ) (1713770658219,1718116789565), powerIntervalFromScaled (742977988136385881/1000000000000000000:ℚ) (6483217655446,6487253286870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19863153332764,19925782647897)⟩,⟨powerIntervalFromScaled (67677842837178207/200000000000000000:ℚ) (2058507845377,2063185166903), powerIntervalFromScaled (810728303127785881/1000000000000000000:ℚ) (7363342972888,7366579814838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (22795956309/17131648000:ℚ) (18640085845971,18693408427988), powerIntervalFromScaled (748724531/513949440:ℚ) (22709921357647,22795527526562)⟩,⟨powerIntervalFromScaled (60933093640649271/125000000000000000:ℚ) (3505886896504,3511167377305), powerIntervalFromScaled (3985327610160613/3906250000000000:ℚ) (10296234363479,10296666599708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (67817155160524271/125000000000000000:ℚ) (4098342498513,4103595182002), powerIntervalFromScaled (33424391186631779/31250000000000000:ℚ) (11029427597802,11030981708685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19863153332764,19925782647897), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241)⟩,⟨powerIntervalFromScaled (76221437225561771/125000000000000000:ℚ) (4859817136743,4864855166996), powerIntervalFromScaled (36561829517781779/31250000000000000:ℚ) (12569249806810,12573383511498)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (748724531/513949440:ℚ) (22709921357647,22795527526562), powerIntervalFromScaled (52076496791/34263296000:ℚ) (24908726188019,25013222417595)⟩,⟨powerIntervalFromScaled (821597856657195661/1000000000000000000:ℚ) (7507791209302,7510882023226), powerIntervalFromScaled (1126497365291902759/1000000000000000000:ℚ) (11894639038129,11897607042375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206)⟩,⟨powerIntervalFromScaled (870522392105495661/1000000000000000000:ℚ) (8168758731939,8171131609637), powerIntervalFromScaled (1171857977153002759/1000000000000000000:ℚ) (12598671250810,12602857002382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26534570692999,26653617290082)⟩,⟨powerIntervalFromScaled (970067273461095661/1000000000000000000:ℚ) (9566380649249,9566989610296), powerIntervalFromScaled (1290536852540602759/1000000000000000000:ℚ) (14499415889812,14507164170912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (52076496791/34263296000:ℚ) (24908726188019,25013222417595), powerIntervalFromScaled (81357037273/51394944000:ℚ) (27217918301779,27343219790495)⟩,⟨powerIntervalFromScaled (479206379166658537/500000000000000000:ℚ) (9399190894044,9400027190694), powerIntervalFromScaled (128677335630283311/100000000000000000:ℚ) (14437865792204,14445492815203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474)⟩,⟨powerIntervalFromScaled (501687879315058537/500000000000000000:ℚ) (10049209884034,10049280820939), powerIntervalFromScaled (132754652040073311/100000000000000000:ℚ) (15109039222616,15118008584281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26534570692999,26653617290082), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28991874406278,29133779443324)⟩,⟨powerIntervalFromScaled (560498604415658537/500000000000000000:ℚ) (11810138810815,11812964623592), powerIntervalFromScaled (146582932158573311/100000000000000000:ℚ) (17455029051046,17469016414050)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (81357037273/51394944000:ℚ) (27217918301779,27343219790495), powerIntervalFromScaled (22127515551/13705318400:ℚ) (28414164137968,28550605300312)⟩,⟨powerIntervalFromScaled (1143906652130059881/1000000000000000000:ℚ) (12163342988065,12166768867051), powerIntervalFromScaled (1324498638841197333/1000000000000000000:ℚ) (15058537760179,15067404600598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716)⟩,⟨powerIntervalFromScaled (1184306277152759881/1000000000000000000:ℚ) (12794085564662,12798619507368), powerIntervalFromScaled (1362746384281597333/1000000000000000000:ℚ) (15696100409573,15706279183977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28991874406278,29133779443324), powerIntervalFromScaled (10676873539/6424368000:ℚ) (30264802290598,30418933122067)⟩,⟨powerIntervalFromScaled (1321302262579959881/1000000000000000000:ℚ) (15005632811857,15014392513548), powerIntervalFromScaled (1511331421016697333/1000000000000000000:ℚ) (18249842603426,18265636415152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (22127515551/13705318400:ℚ) (28414164137968,28550605300312), powerIntervalFromScaled (169198658719/102789888000:ℚ) (29638308919320,29786390964900)⟩,⟨powerIntervalFromScaled (1215479954987774001/1000000000000000000:ℚ) (13287565769645,13292997994088), powerIntervalFromScaled (1402646213053960869/1000000000000000000:ℚ) (16369965059144,16381571013115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501)⟩,⟨powerIntervalFromScaled (1253369951002174001/1000000000000000000:ℚ) (13895185121451,13901759571073), powerIntervalFromScaled (1438212830614060869/1000000000000000000:ℚ) (16978078146622,16991006393543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (30264802290598,30418933122067), powerIntervalFromScaled (1360657997/803046000:ℚ) (31567388162579,31734286339258)⟩,⟨powerIntervalFromScaled (1400543770250774001/1000000000000000000:ℚ) (16334235991949,16345765256900), powerIntervalFromScaled (1597435750489760869/1000000000000000000:ℚ) (19783849372607,19803268953244)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (169198658719/102789888000:ℚ) (29638308919320,29786390964900), powerIntervalFromScaled (20287170683/12092928000:ℚ) (30890449985310,31050681387414)⟩,⟨powerIntervalFromScaled (321798775380054767/250000000000000000:ℚ) (14444759139671,14452399724288), powerIntervalFromScaled (370248770892530251/250000000000000000:ℚ) (17718705124076,17733286101144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109)⟩,⟨powerIntervalFromScaled (330605586754054767/250000000000000000:ℚ) (15024165290159,15032962491758), powerIntervalFromScaled (378430988609905251/250000000000000000:ℚ) (18291940547522,18307831450043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31567388162579,31734286339258), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32899735398680,33079950217677)⟩,⟨powerIntervalFromScaled (370025756461529767/250000000000000000:ℚ) (17703161289871,17717707115409), powerIntervalFromScaled (420980491649105251/250000000000000000:ℚ) (21363151683147,21386483263257)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (20287170683/12092928000:ℚ) (30890449985310,31050681387414), powerIntervalFromScaled (14640270241/8565824000:ℚ) (32170683157534,32343579559604)⟩,⟨powerIntervalFromScaled (679520273506760057/500000000000000000:ℚ) (15633964910981,15644014161009), powerIntervalFromScaled (1559532023290042107/1000000000000000000:ℚ) (19103790494395,19121580711189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643)⟩,⟨powerIntervalFromScaled (695725536772060057/500000000000000000:ℚ) (16179996196046,16191195695700), powerIntervalFromScaled (1589265637993942107/1000000000000000000:ℚ) (19636633679021,19655697645051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32899735398680,33079950217677), powerIntervalFromScaled (226040897/128487360:ℚ) (34261945764880,34456034169900)⟩,⟨powerIntervalFromScaled (779984544175260057/500000000000000000:ℚ) (19111589616033,19129398323401), powerIntervalFromScaled (1770777484319642107/1000000000000000000:ℚ) (22986925177566,23014454445004)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (14640270241/8565824000:ℚ) (32170683157534,32343579559604), powerIntervalFromScaled (709217555741/411159552000:ℚ) (32821363825433,33000788309588)⟩,⟨powerIntervalFromScaled (1459372091093275209/1000000000000000000:ℚ) (17343138691696,17356875885728), powerIntervalFromScaled (1571804640120301391/1000000000000000000:ℚ) (19323165664611,19341477731872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711)⟩,⟨powerIntervalFromScaled (1488811101106575209/1000000000000000000:ℚ) (17855079549298,17869969770349), powerIntervalFromScaled (1599981287332601391/1000000000000000000:ℚ) (19829787287787,19849318159970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (34261945764880,34456034169900), powerIntervalFromScaled (22812480137/12848736000:ℚ) (34954280996780,35155517411750)⟩,⟨powerIntervalFromScaled (1668498351827875209/1000000000000000000:ℚ) (21078728201626,21101342450869), powerIntervalFromScaled (1787277550336501391/1000000000000000000:ℚ) (23299583881978,23327940778467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (709217555741/411159552000:ℚ) (32821363825433,33000788309588), powerIntervalFromScaled (357851069957/205579776000:ℚ) (33479102791275,33665186916261)⟩,⟨powerIntervalFromScaled (748036703884317077/500000000000000000:ℚ) (17982086156136,17997265728936), powerIntervalFromScaled (161050273445388169/100000000000000000:ℚ) (20020015956951,20040009315788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502)⟩,⟨powerIntervalFromScaled (761984178017567077/500000000000000000:ℚ) (18472539807512,18488848807957), powerIntervalFromScaled (163708271097798169/100000000000000000:ℚ) (20503111074220,20524290595049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (34954280996780,35155517411750), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35654119471336,35862645956018)⟩,⟨powerIntervalFromScaled (854682562451667077/500000000000000000:ℚ) (21834945748116,21859479221094), powerIntervalFromScaled (183024863842958169/100000000000000000:ℚ) (24120022831501,24150580045419)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (357851069957/205579776000:ℚ) (33479102791275,33665186916261), powerIntervalFromScaled (240728908029/137053184000:ℚ) (34143911628380,34336787824166)⟩,⟨powerIntervalFromScaled (383200779528851909/250000000000000000:ℚ) (18628734374448,18645407027712), powerIntervalFromScaled (1649239063271535531/1000000000000000000:ℚ) (20725254599087,20746985088544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982)⟩,⟨powerIntervalFromScaled (389778750507751909/250000000000000000:ℚ) (19096349970820,19114122551501), powerIntervalFromScaled (1674182559553135531/1000000000000000000:ℚ) (21183410340413,21206287963987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35654119471336,35862645956018), powerIntervalFromScaled (23229261011/12848736000:ℚ) (36361473480222,36577433023499)⟩,⟨powerIntervalFromScaled (437576196530376909/250000000000000000:ℚ) (22600835447709,22627351178943), powerIntervalFromScaled (1873303583204835531/1000000000000000000:ℚ) (24950932278534,24983758904594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (240728908029/137053184000:ℚ) (34143911628380,34336787824166), powerIntervalFromScaled (36433565413/20557977600:ℚ) (34815801824397,35015603386849)⟩,⟨powerIntervalFromScaled (98097497520273183/62500000000000000:ℚ) (19282982973783,19301199184544), powerIntervalFromScaled (1688012238902090491/1000000000000000000:ℚ) (21438779719743,21462302959483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532)⟩,⟨powerIntervalFromScaled (99640604895848183/62500000000000000:ℚ) (19726399152864,19745679768081), powerIntervalFromScaled (1711279340070390491/1000000000000000000:ℚ) (21870571627993,21895196458503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (36361473480222,36577433023499), powerIntervalFromScaled (2929706431/1606092000:ℚ) (37076355224208,37299891738395)⟩,⟨powerIntervalFromScaled (111957259094285683/62500000000000000:ℚ) (23376312425958,23404873355720), powerIntervalFromScaled (1916441074056690491/1000000000000000000:ℚ) (25792226602313,25827391656778)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (36433565413/20557977600:ℚ) (34815801824397,35015603386849), powerIntervalFromScaled (735155892433/411159552000:ℚ) (35494784782700,35701645868329)⟩,⟨powerIntervalFromScaled (803171351305897933/500000000000000000:ℚ) (19944734180431,19964544200225), powerIntervalFromScaled (863410453440689859/500000000000000000:ℚ) (22160491971398,22185863360447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220)⟩,⟨powerIntervalFromScaled (814685527594297933/500000000000000000:ℚ) (20362578946873,20383411704067), powerIntervalFromScaled (874185796885239859/500000000000000000:ℚ) (22564483900596,22590904691550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (37076355224208,37299891738395), powerIntervalFromScaled (4729208377/2569747200:ℚ) (37798776814636,38030035129887)⟩,⟨powerIntervalFromScaled (916199021296447933/500000000000000000:ℚ) (24161294181975,24191963155251), powerIntervalFromScaled (979829916518589859/500000000000000000:ℚ) (26643822495554,26681394914774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (735155892433/411159552000:ℚ) (35494784782700,35701645868329), powerIntervalFromScaled (123606746101/68526592000:ℚ) (36180871823751,36394927444534)⟩,⟨powerIntervalFromScaled (41078753550481059/25000000000000000:ℚ) (20613892677800,20635346531919), powerIntervalFromScaled (441415936152753127/250000000000000000:ℚ) (22890294396189,22917569111781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027)⟩,⟨powerIntervalFromScaled (41611945815713559/25000000000000000:ℚ) (21004783300500,21027211960014), powerIntervalFromScaled (446364473690078127/250000000000000000:ℚ) (23265038424782,23293303578328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (37798776814636,38030035129887), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38528750274865,38767876133651)⟩,⟨powerIntervalFromScaled (46838733630321059/25000000000000000:ℚ) (24955700461767,24988540227305), powerIntervalFromScaled (500739653380678127/250000000000000000:ℚ) (27505638844042,27545687483091)⟩⟩])

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (123606746101/68526592000:ℚ) (36180871823751,36394927444534), powerIntervalFromScaled (748125060779/411159552000:ℚ) (36874074186421,37095460204707)⟩,⟨powerIntervalFromScaled (1679981103279290071/1000000000000000000:ℚ) (21290365475378,21313512962207), powerIntervalFromScaled (902269730046767129/500000000000000000:ℚ) (23628092301952,23657325298461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053)⟩,⟨powerIntervalFromScaled (1699568739318290071/1000000000000000000:ℚ) (21652908399841,21676976374765), powerIntervalFromScaled (911268424364067129/500000000000000000:ℚ) (23972128659534,24002286225868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38528750274865,38767876133651), powerIntervalFromScaled (24062822759/12848736000:ℚ) (39266287541675,39513427593348)⟩,⟨powerIntervalFromScaled (1914768948390690071/1000000000000000000:ℚ) (25759453141010,25794526350428), powerIntervalFromScaled (1023168099478817129/500000000000000000:ℚ) (28377596615011,28420190246394)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (748125060779/411159552000:ℚ) (36874074186421,37095460204707), powerIntervalFromScaled (500911568577/274106368000:ℚ) (37223347103520,37448449533303)⟩,⟨powerIntervalFromScaled (866577087110718967/500000000000000000:ℚ) (22278978711619,22304656787775), powerIntervalFromScaled (1807966128790662883/1000000000000000000:ℚ) (23693475948856,23722884105911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073)⟩,⟨powerIntervalFromScaled (875481133971668967/500000000000000000:ℚ) (22613202846727,22639750897444), powerIntervalFromScaled (1825050020667662883/1000000000000000000:ℚ) (24020294120857,24050581698425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (39266287541675,39513427593348), powerIntervalFromScaled (9666807191/5139494400:ℚ) (39637896309456,39889098733012)⟩,⟨powerIntervalFromScaled (986187754873418967/500000000000000000:ℚ) (26896021889956,26934314839098), powerIntervalFromScaled (2052031048761562883/1000000000000000000:ℚ) (28492703998182,28535636507902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (500911568577/274106368000:ℚ) (37223347103520,37448449533303), powerIntervalFromScaled (94326205619/51394944000:ℚ) (37574403029286,37803256152769)⟩,⟨powerIntervalFromScaled (1751761729454293181/1000000000000000000:ℚ) (22628243776564,22654831146589), powerIntervalFromScaled (913624692587565059/500000000000000000:ℚ) (24062470255710,24092871792114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695)⟩,⟨powerIntervalFromScaled (1768665214628093181/1000000000000000000:ℚ) (22946995618970,22974419629912), powerIntervalFromScaled (921704843083865059/500000000000000000:ℚ) (24373078544989,24404322607976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (39637896309456,39889098733012), powerIntervalFromScaled (6067803299/3212184000:ℚ) (40011400466640,40266702262073)⟩,⟨powerIntervalFromScaled (1993216650047893181/1000000000000000000:ℚ) (27310986396974,27350472300805), powerIntervalFromScaled (1036796998052765059/500000000000000000:ℚ) (28929866729906,28974092342560)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (94326205619/51394944000:ℚ) (37574403029286,37803256152769), powerIntervalFromScaled (1515703874077/822319104000:ℚ) (37927243346202,38159881550483)⟩,⟨powerIntervalFromScaled (1770374735581318233/1000000000000000000:ℚ) (22979310086619,23006819272539), powerIntervalFromScaled (461634984102757311/250000000000000000:ℚ) (24433387587815,24464795903355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078)⟩,⟨powerIntervalFromScaled (1786363705000518233/1000000000000000000:ℚ) (23282232873310,23310543681200), powerIntervalFromScaled (465441634967632311/250000000000000000:ℚ) (24727416628741,24759628801090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (40011400466640,40266702262073), powerIntervalFromScaled (48750816829/25697472000:ℚ) (40386801481578,40646239760748)⟩,⟨powerIntervalFromScaled (2014074479316718233/1000000000000000000:ℚ) (27728271568585,27768966267762), powerIntervalFromScaled (523793939359382311/250000000000000000:ℚ) (29369494368207,29415029983202)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515703874077/822319104000:ℚ) (37927243346202,38159881550483), powerIntervalFromScaled (2029584611/1096425472:ℚ) (38281869431890,38518327208656)⟩,⟨powerIntervalFromScaled (1788993054064828271/1000000000000000000:ℚ) (23332166767622,23360610262696), powerIntervalFromScaled (74633505318594771/40000000000000000:ℚ) (24806216916920,24838645383360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791)⟩,⟨powerIntervalFromScaled (1804057588881628271/1000000000000000000:ℚ) (23618902347782,23648110745614), powerIntervalFromScaled (75204816791134771/40000000000000000:ℚ) (25083295854728,25116487716510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (40386801481578,40646239760748), powerIntervalFromScaled (24479603633/12848736000:ℚ) (40764100817465,41027712803770)⟩,⟨powerIntervalFromScaled (2034948867602428271/1000000000000000000:ℚ) (28147868327395,28189787650056), powerIntervalFromScaled (84671047699050771/40000000000000000:ℚ) (29811577776720,29858440282773)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (2029584611/1096425472:ℚ) (38281869431890,38518327208656), powerIntervalFromScaled (1528673042423/822319104000:ℚ) (38638282659145,38878594604368)⟩,⟨powerIntervalFromScaled (36152330957644743/20000000000000000:ℚ) (23686803064625,23716193333320), powerIntervalFromScaled (942571163467970263/500000000000000000:ℚ) (25180947332354,25214409293389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849)⟩,⟨powerIntervalFromScaled (36434934353232743/20000000000000000:ℚ) (23956991897061,23987108634100), powerIntervalFromScaled (949235582792020263/500000000000000000:ℚ) (25440703820916,25474886908312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (40764100817465,41027712803770), powerIntervalFromScaled (49167597703/25697472000:ℚ) (41143299932372,41411122960428)⟩,⟨powerIntervalFromScaled (41116793728794743/20000000000000000:ℚ) (28569767705648,28612927467369), powerIntervalFromScaled (1069197581270970263/500000000000000000:ℚ) (30256107927318,30304314202392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (1528673042423/822319104000:ℚ) (38638282659145,38878594604368), powerIntervalFromScaled (383789406649/205579776000:ℚ) (38996484395977,39240685209616)⟩,⟨powerIntervalFromScaled (1826245081497656541/1000000000000000000:ℚ) (24043208339013,24073557816976), powerIntervalFromScaled (476113468006680017/250000000000000000:ℚ) (25557568038243,25592076809453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744)⟩,⟨powerIntervalFromScaled (1839430944271756541/1000000000000000000:ℚ) (24296489489876,24327525271669), powerIntervalFromScaled (479204654659880017/250000000000000000:ℚ) (25799628238074,25834814043355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (41143299932372,41411122960428), powerIntervalFromScaled (2468799407/1284873600:ℚ) (41524400279293,41796471794612)⟩,⟨powerIntervalFromScaled (2076746808820356541/1000000000000000000:ℚ) (28993960842601,29038376846358), powerIntervalFromScaled (540008132631580017/250000000000000000:ℚ) (30703075897568,30752642808808)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (383789406649/205579776000:ℚ) (38996484395977,39240685209616), powerIntervalFromScaled (513880736923/274106368000:ℚ) (39356476005645,39604600491344)⟩,⟨powerIntervalFromScaled (1844878520835422763/1000000000000000000:ℚ) (24401372065744,24432693159783), powerIntervalFromScaled (1923772123512153797/1000000000000000000:ℚ) (25936068350780,25971637219581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482)⟩,⟨powerIntervalFromScaled (1857110123156522763/1000000000000000000:ℚ) (24637383206511,24669348694891), powerIntervalFromScaled (1935162621925953797/1000000000000000000:ℚ) (26160056927328,26196256898843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (41524400279293,41796471794612), powerIntervalFromScaled (49584378577/25697472000:ℚ) (41907403306179,42183760864850)⟩,⟨powerIntervalFromScaled (2097670109167022763/1000000000000000000:ℚ) (29420438982030,29466127018154), powerIntervalFromScaled (2181688160862753797/1000000000000000000:ℚ) (31152472868248,31203417271923)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (513880736923/274106368000:ℚ) (39356476005645,39604600491344), powerIntervalFromScaled (774063397471/411159552000:ℚ) (39718258846693,39970341911487)⟩,⟨powerIntervalFromScaled (1863516733252598077/1000000000000000000:ℚ) (24761283830654,24793588918711), powerIntervalFromScaled (242887117276531947/125000000000000000:ℚ) (26316437695637,26353079921243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614)⟩,⟨powerIntervalFromScaled (1874784110245998077/1000000000000000000:ℚ) (24979661236366,25012567049458), powerIntervalFromScaled (244187877503119447/125000000000000000:ℚ) (26521977817803,26559203359960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (41907403306179,42183760864850), powerIntervalFromScaled (24896384507/12848736000:ℚ) (42292310455980,42572991724351)⟩,⟨powerIntervalFromScaled (2118609463305998077/1000000000000000000:ℚ) (29849193469763,29896169315906), powerIntervalFromScaled (275420239937331947/125000000000000000:ℚ) (31604290120991,31656628862432)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (774063397471/411159552000:ℚ) (39718258846693,39970341911487), powerIntervalFromScaled (310922275823/164463820800:ℚ) (40081834272988,40337910927006)⟩,⟨powerIntervalFromScaled (1882159587513589053/1000000000000000000:ℚ) (25122933327882,25156234759017), powerIntervalFromScaled (981214087231508497/500000000000000000:ℚ) (26698665605421,26736394418798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270)⟩,⟨powerIntervalFromScaled (1892452762930289053/1000000000000000000:ℚ) (25323311875628,25357168587862), powerIntervalFromScaled (985919829544708497/500000000000000000:ℚ) (26885378944312,26923641417569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (42292310455980,42572991724351), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42679123166681,42964165921047)⟩,⟨powerIntervalFromScaled (2139564748442289053/1000000000000000000:ℚ) (30280215751351,30328495172448), powerIntervalFromScaled (1112526836933558497/500000000000000000:ℚ) (32058519035959,32112268949506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (310922275823/164463820800:ℚ) (40081834272988,40337910927006), powerIntervalFromScaled (65045665137/34263296000:ℚ) (40447203633757,40707308989931)⟩,⟨powerIntervalFromScaled (190080695376462663/100000000000000000:ℚ) (25486310357366,25520620451734), powerIntervalFromScaled (99088284604490433/50000000000000000:ℚ) (27082741717247,27121570321077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190)⟩,⟨powerIntervalFromScaled (191011594003292663/100000000000000000:ℚ) (25668323524991,25703141667111), powerIntervalFromScaled (99508619340785433/50000000000000000:ℚ) (27250248445139,27289559165993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42679123166681,42964165921047), powerIntervalFromScaled (784524217/401523000:ℚ) (43067842871340,43357284997631)⟩,⟨powerIntervalFromScaled (216053584313392663/100000000000000000:ℚ) (30713497369768,30763096117999), powerIntervalFromScaled (112338164642990433/50000000000000000:ℚ) (32515151089622,32570328998563)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (65045665137/34263296000:ℚ) (40447203633757,40707308989931), powerIntervalFromScaled (1567580547461/822319104000:ℚ) (40814368273616,41078537547389)⟩,⟨powerIntervalFromScaled (479864675877374851/250000000000000000:ℚ) (25851404822437,25886735871270), powerIntervalFromScaled (1000554676190148209/500000000000000000:ℚ) (27468655770372,27508597339012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759)⟩,⟨powerIntervalFromScaled (481943375446499851/250000000000000000:ℚ) (26014684687462,26050474746538), powerIntervalFromScaled (1004250526208648209/500000000000000000:ℚ) (27616574559905,27656944800881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (43067842871340,43357284997631), powerIntervalFromScaled (2016717613/1027898880:ℚ) (43458470998126,43752350491595)⟩,⟨powerIntervalFromScaled (545380656816949851/250000000000000000:ℚ) (31149029963218,31199963777975), powerIntervalFromScaled (1134245323400448209/500000000000000000:ℚ) (32974177852600,33030800569121)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (1567580547461/822319104000:ℚ) (40814368273616,41078537547389), powerIntervalFromScaled (787032565817/411159552000:ℚ) (41183329532612,41451598041649)⟩,⟨powerIntervalFromScaled (969057354792356227/500000000000000000:ℚ) (26218206727465,26254570993057), powerIntervalFromScaled (252557377257354003/125000000000000000:ℚ) (27856397603923,27897465283368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035)⟩,⟨powerIntervalFromScaled (972712654902906227/500000000000000000:ℚ) (26362383966239,26399156385680), powerIntervalFromScaled (253353188324679003/125000000000000000:ℚ) (27984345627467,28025786617112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (43458470998126,43752350491595), powerIntervalFromScaled (25313165381/12848736000:ℚ) (43851008970357,44149363935274)⟩,⟨powerIntervalFromScaled (1101262491017856227/500000000000000000:ℚ) (31586805262994,31639089870849), powerIntervalFromScaled (286279450927666503/125000000000000000:ℚ) (33435590987578,33493675312707)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (787032565817/411159552000:ℚ) (41183329532612,41451598041649), powerIntervalFromScaled (526849905269/274106368000:ℚ) (41554088746251,41826491910156)⟩,⟨powerIntervalFromScaled (1956774846137186627/1000000000000000000:ℚ) (26586706175626,26624115891316), powerIntervalFromScaled (2039814553261548127/1000000000000000000:ℚ) (28245957154691,28288164062541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783)⟩,⟨powerIntervalFromScaled (1963071227069186627/1000000000000000000:ℚ) (26711410062655,26749175242225), powerIntervalFromScaled (2045145601524248127/1000000000000000000:ℚ) (28353550083917,28396073006793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (43851008970357,44149363935274), powerIntervalFromScaled (50834721199/25697472000:ℚ) (44245458206533,44548326855879)⟩,⟨powerIntervalFromScaled (2223542789911686627/1000000000000000000:ℚ) (32026815091428,32080466206096), powerIntervalFromScaled (2311998047833848127/1000000000000000000:ℚ) (33899382247281,33958944970839)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (526849905269/274106368000:ℚ) (41554088746251,41826491910156), powerIntervalFromScaled (79351714999/41115955200:ℚ) (41926647245539,42203220585566)⟩,⟨powerIntervalFromScaled (493859747150054879/250000000000000000:ℚ) (26956893366693,26995360736853), powerIntervalFromScaled (2059175823510763867/1000000000000000000:ℚ) (28637324454984,28680683680409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506)⟩,⟨powerIntervalFromScaled (495177779472354879/250000000000000000:ℚ) (27061751774168,27100520070000), powerIntervalFromScaled (2063461190804763867/1000000000000000000:ℚ) (28724176460614,28767792457292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (44245458206533,44548326855879), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44641820120376,44949240775538)⟩,⟨powerIntervalFromScaled (561143983657104879/250000000000000000:ℚ) (32469051359867,32524084682179), powerIntervalFromScaled (2333777842507963867/1000000000000000000:ℚ) (34365543472508,34426601373055)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (79351714999/41115955200:ℚ) (41926647245539,42203220585566), powerIntervalFromScaled (1593518884153/822319104000:ℚ) (42301006357009,42581785495779)⟩,⟨powerIntervalFromScaled (1994107013672663511/1000000000000000000:ℚ) (27328758594956,27368295794972), powerIntervalFromScaled (2078542695691671391/1000000000000000000:ℚ) (29030489630575,29075014234282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474)⟩,⟨powerIntervalFromScaled (1998344847894463511/1000000000000000000:ℚ) (27413397992448,27453179717060), powerIntervalFromScaled (2081772129461171391/1000000000000000000:ℚ) (29096213382301,29140933549359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44641820120376,44949240775538), powerIntervalFromScaled (51251502073/25697472000:ℚ) (45040096120863,45352107211333)⟩,⟨powerIntervalFromScaled (2265624301156363511/1000000000000000000:ℚ) (32913506066763,32969937284632), powerIntervalFromScaled (2355574867247071391/1000000000000000000:ℚ) (34834066590249,34896636435039)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676)⟩ ![
    ⟨⟨powerIntervalFromScaled (1593518884153/822319104000:ℚ) (42301006357009,42581785495779), powerIntervalFromScaled (3193522352479/1644638208000:ℚ) (42488861555640,42771756983866)⟩,⟨powerIntervalFromScaled (505545728873827039/250000000000000000:ℚ) (27891024812089,27932193438839), powerIntervalFromScaled (2078871930017069141/1000000000000000000:ℚ) (29037187902768,29081732427608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922)⟩,⟨powerIntervalFromScaled (506344100050877039/250000000000000000:ℚ) (27955206621697,27996562518990), powerIntervalFromScaled (2081569548622669141/1000000000000000000:ℚ) (29092089193234,29136797082320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (45040096120863,45352107211333), powerIntervalFromScaled (102711394583/51394944000:ℚ) (45239952342615,45554273095499)⟩,⟨powerIntervalFromScaled (574022972970177039/250000000000000000:ℚ) (33560200422155,33618681050549), powerIntervalFromScaled (2357123541180369141/1000000000000000000:ℚ) (34867430658326,34930108518593)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (3193522352479/1644638208000:ℚ) (42488861555640,42771756983866), powerIntervalFromScaled (15686308513/8061952000:ℚ) (42677167402757,42962188063981)⟩,⟨powerIntervalFromScaled (1015782159579450849/500000000000000000:ℚ) (28079701306027,28121421061033), powerIntervalFromScaled (83540565390209013/40000000000000000:ℚ) (29233573214916,29278702791828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755)⟩,⟨powerIntervalFromScaled (1017115927631000849/500000000000000000:ℚ) (28133422904259,28175299916200), powerIntervalFromScaled (83627094825305013/40000000000000000:ℚ) (29277689364327,29322950629976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (45239952342615,45554273095499), powerIntervalFromScaled (5145989251/2569747200:ℚ) (45440287612261,45756927675337)⟩,⟨powerIntervalFromScaled (1153336698928200849/500000000000000000:ℚ) (33785720732086,33844920292336), powerIntervalFromScaled (94719523835633013/40000000000000000:ℚ) (35101773938232,35165211775346)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961)⟩ ![
    ⟨⟨powerIntervalFromScaled (15686308513/8061952000:ℚ) (42677167402757,42962188063981), powerIntervalFromScaled (128259660833/65785528320:ℚ) (42865924062936,43153078913292)⟩,⟨powerIntervalFromScaled (2040946649216789991/1000000000000000000:ℚ) (28268794753448,28311068689084), powerIntervalFromScaled (2098157640524288829/1000000000000000000:ℚ) (29430399550483,29476117402496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456)⟩,⟨powerIntervalFromScaled (2043085718992189991/1000000000000000000:ℚ) (28311961672083,28354362374217), powerIntervalFromScaled (2099783924640688829/1000000000000000000:ℚ) (29463633187234,29509450555728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (45440287612261,45756927675337), powerIntervalFromScaled (103128175457/51394944000:ℚ) (45641102104607,45960071139081)⟩,⟨powerIntervalFromScaled (2317258670167189991/1000000000000000000:ℚ) (34011794453900,34071716889800), powerIntervalFromScaled (2378856863103188829/1000000000000000000:ℚ) (35336699835490,35400901804340)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (128259660833/65785528320:ℚ) (42865924062936,43153078913292), powerIntervalFromScaled (1606488052499/822319104000:ℚ) (43055131700476,43344429708673)⟩,⟨powerIntervalFromScaled (410065978130097951/200000000000000000:ℚ) (28458303972474,28501135137473), powerIntervalFromScaled (2107802431247718901/1000000000000000000:ℚ) (29627665711458,29673975058043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247)⟩,⟨powerIntervalFromScaled (410387595002257951/200000000000000000:ℚ) (28490821567369,28533748529776), powerIntervalFromScaled (2108889193105118901/1000000000000000000:ℚ) (29649919277017,29696295469155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (45641102104607,45960071139081), powerIntervalFromScaled (51668282947/25697472000:ℚ) (45842395994165,46163703674654)⟩,⟨powerIntervalFromScaled (465569538963517951/200000000000000000:ℚ) (34238420616405,34299069870117), powerIntervalFromScaled (2389729827845818901/1000000000000000000:ℚ) (35572207374286,35637177628334)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606488052499/822319104000:ℚ) (43055131700476,43344429708673), powerIntervalFromScaled (1073153563057/548212736000:ℚ) (43244790479406,43536240626711)⟩,⟨powerIntervalFromScaled (2059714028515197041/1000000000000000000:ℚ) (28648227786653,28691619226108), powerIntervalFromScaled (2117448490928307491/1000000000000000000:ℚ) (29825370505225,29872274562295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094)⟩,⟨powerIntervalFromScaled (2060788607013497041/1000000000000000000:ℚ) (28670001237770,28713457025067), powerIntervalFromScaled (2117993158566607491/1000000000000000000:ℚ) (29836546254158,29883483985260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (45842395994165,46163703674654), powerIntervalFromScaled (103544956331/51394944000:ℚ) (46044169455159,46367825469673)⟩,⟨powerIntervalFromScaled (2338440457884097041/1000000000000000000:ℚ) (34465598253409,34526978265461), powerIntervalFromScaled (2400606975224507491/1000000000000000000:ℚ) (35808295583776,35874038275055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1073153563057/548212736000:ℚ) (43244790479406,43536240626711), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1034549523970187231/500000000000000000:ℚ) (28838565024924,28882519780286), powerIntervalFromScaled (2127095803648079251/1000000000000000000:ℚ) (30023512744519,30071014724424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1034818799385137231/500000000000000000:ℚ) (28849499336359,28893486507700), powerIntervalFromScaled (2127095803648079251/1000000000000000000:ℚ) (30023512744519,30071014724424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (46044169455159,46367825469673), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46246422661527,46572436711448)⟩,⟨powerIntervalFromScaled (1174518472757837231/500000000000000000:ℚ) (34693326403691,34755441112976), powerIntervalFromScaled (2411488290422379251/1000000000000000000:ℚ) (36044963498049,36111482777160)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (7588043039/25697472000:ℚ) (691551059381,700038389680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (7588043039/25697472000:ℚ) (691551059381,700038389680), powerIntervalFromScaled (21292850629/51394944000:ℚ) (1451832013593,1464681629290)⟩,⟨powerIntervalFromScaled (189453692776760057/500000000000000000:ℚ) (2427725704463,2432665621733), powerIntervalFromScaled (655663002871897333/1000000000000000000:ℚ) (5402431220266,5407209863105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235)⟩,⟨powerIntervalFromScaled (206200371179510057/500000000000000000:ℚ) (2747011421704,2752112696559), powerIntervalFromScaled (678792703011597333/1000000000000000000:ℚ) (5682669235931,5687282750470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1535490146331,1548683961643)⟩,⟨powerIntervalFromScaled (185253576159110057/500000000000000000:ℚ) (2349615884193,2354507426413), powerIntervalFromScaled (651939333665597333/1000000000000000000:ℚ) (5357733678938,5362536757759)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (21292850629/51394944000:ℚ) (1451832013593,1464681629290), powerIntervalFromScaled (48702465809/102789888000:ℚ) (1947893554073,1962497964034)⟩,⟨powerIntervalFromScaled (263335171564008537/500000000000000000:ℚ) (3924681315465,3929955747893), powerIntervalFromScaled (66264817589403311/100000000000000000:ℚ) (5486592868922,5491324063913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405)⟩,⟨powerIntervalFromScaled (282411209895458537/500000000000000000:ℚ) (4346203515421,4351406959270), powerIntervalFromScaled (69598099217363311/100000000000000000:ℚ) (5893785711925,5898261672370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1535490146331,1548683961643), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2062431627947,2077352739397)⟩,⟨powerIntervalFromScaled (257592432795858537/500000000000000000:ℚ) (3800459216829,3805742464683), powerIntervalFromScaled (65428236262023311/100000000000000000:ℚ) (5385844907640,5390632680321)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (48702465809/102789888000:ℚ) (1947893554073,1962497964034), powerIntervalFromScaled (103521696169/205579776000:ℚ) (2225828349247,2241151211620)⟩,⟨powerIntervalFromScaled (581870599730495661/1000000000000000000:ℚ) (4538879179181,4544030262372), powerIntervalFromScaled (650676338076333969/1000000000000000000:ℚ) (5342599693338,5347410924803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544)⟩,⟨powerIntervalFromScaled (622228068838095661/1000000000000000000:ℚ) (5005310980928,5010287611751), powerIntervalFromScaled (688700027096133969/1000000000000000000:ℚ) (5804061169264,5808596939186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2062431627947,2077352739397), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2357788835008,2373395864094)⟩,⟨powerIntervalFromScaled (568646134483095661/1000000000000000000:ℚ) (4389189534083,4394382340128), powerIntervalFromScaled (639222530688933969/1000000000000000000:ℚ) (5205969860428,5210851887639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (103521696169/205579776000:ℚ) (2225828349247,2241151211620), powerIntervalFromScaled (1370480759/2569747200:ℚ) (2524014031752,2539931121915)⟩,⟨powerIntervalFromScaled (589681791281904321/1000000000000000000:ℚ) (4628033425390,4633156275992), powerIntervalFromScaled (657972288607702759/1000000000000000000:ℚ) (5430209626949,5434972815747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (632156553222304321/1000000000000000000:ℚ) (5122238574162,5127161452425), powerIntervalFromScaled (698219967881802759/1000000000000000000:ℚ) (5921463865158,5925920978651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2357788835008,2373395864094), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627)⟩,⟨powerIntervalFromScaled (574585358610704321/1000000000000000000:ℚ) (4456221160457,4461396174274), powerIntervalFromScaled (644776240031602759/1000000000000000000:ℚ) (5272079769822,5276928176097)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1370480759/2569747200:ℚ) (2524014031752,2539931121915), powerIntervalFromScaled (115755225271/205579776000:ℚ) (2842672793321,2859046842086)⟩,⟨powerIntervalFromScaled (74116435039936771/125000000000000000:ℚ) (4665284537841,4670394859082), powerIntervalFromScaled (165181856044539257/250000000000000000:ℚ) (5463409710087,5468154161157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818)⟩,⟨powerIntervalFromScaled (79678973668286771/125000000000000000:ℚ) (5184709345292,5189601929461), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3013524666221,3030075184672)⟩,⟨powerIntervalFromScaled (71978580757611771/125000000000000000:ℚ) (4470293611731,4475464705723), powerIntervalFromScaled (161413691528389257/250000000000000000:ℚ) (5282561522271,5287404488275)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (115755225271/205579776000:ℚ) (2842672793321,2859046842086), powerIntervalFromScaled (60935994911/102789888000:ℚ) (3182016992238,3198698151407)⟩,⟨powerIntervalFromScaled (295813569227849461/500000000000000000:ℚ) (4650321615428,4655437020925), powerIntervalFromScaled (329475101531215701/500000000000000000:ℚ) (5441986458505,5446743033848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382)⟩,⟨powerIntervalFromScaled (319028947729099461/500000000000000000:ℚ) (5192139657747,5197028566574), powerIntervalFromScaled (351690928896265701/500000000000000000:ℚ) (5985430128612,5989842976565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3013524666221,3030075184672), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3374368150082,3391148713666)⟩,⟨powerIntervalFromScaled (286191041114899461/500000000000000000:ℚ) (4431317143778,4436498938035), powerIntervalFromScaled (320932507886215701/500000000000000000:ℚ) (5237392597977,5242258794113)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (60935994911/102789888000:ℚ) (3182016992238,3198698151407), powerIntervalFromScaled (127988754373/205579776000:ℚ) (3542250076082,3559076344954)⟩,⟨powerIntervalFromScaled (117155706462847449/200000000000000000:ℚ) (4583414805455,4588552096663), powerIntervalFromScaled (40790735824673651/62500000000000000:ℚ) (5366276501570,5371074951292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246)⟩,⟨powerIntervalFromScaled (126808307417007449/200000000000000000:ℚ) (5144533712764,5149445904195), powerIntervalFromScaled (43689751125348651/62500000000000000:ℚ) (5931561988209,5936012179297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3374368150082,3391148713666), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3757488658209,3774320577648)⟩,⟨powerIntervalFromScaled (112850821808967449/200000000000000000:ℚ) (4339825958075,4345030928339), powerIntervalFromScaled (39588541088148651/62500000000000000:ℚ) (5137139411611,5142055162786)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (127988754373/205579776000:ℚ) (3542250076082,3559076344954), powerIntervalFromScaled (33526379731/51394944000:ℚ) (3923567376597,3940364994417)⟩,⟨powerIntervalFromScaled (143849457125646751/250000000000000000:ℚ) (4465415718802,4470588178723), powerIntervalFromScaled (5014422718255601/7812500000000000:ℚ) (5237167546983,5242033857465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249)⟩,⟨powerIntervalFromScaled (156347999754846751/250000000000000000:ℚ) (5042480309958,5047440274472), powerIntervalFromScaled (10782586705964327/15625000000000000:ℚ) (5821101822288,5825626385260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3757488658209,3774320577648), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4163095080558,4179787037507)⟩,⟨powerIntervalFromScaled (137863906048396751/250000000000000000:ℚ) (4196985197754,4202220792815), powerIntervalFromScaled (19385070303875529/31250000000000000:ℚ) (4982963508798,4987949969466)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (33526379731/51394944000:ℚ) (3923567376597,3940364994417), powerIntervalFromScaled (73169524013/102789888000:ℚ) (4750199427810,4766373207468)⟩,⟨powerIntervalFromScaled (103627297297438207/200000000000000000:ℚ) (3832262642612,3837544181287), powerIntervalFromScaled (647043311146816351/1000000000000000000:ℚ) (5299141688525,5303975988113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445)⟩,⟨powerIntervalFromScaled (114255830617898207/200000000000000000:ℚ) (4418867039356,4424052148056), powerIntervalFromScaled (697037504450216351/1000000000000000000:ℚ) (5906841204960,5911308298682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4163095080558,4179787037507), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5042562063833,5058351549936)⟩,⟨powerIntervalFromScaled (97787730448078207/200000000000000000:ℚ) (3521360631644,3526642117205), powerIntervalFromScaled (623090540750716351/1000000000000000000:ℚ) (5015434582994,5020406713641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (73169524013/102789888000:ℚ) (4750199427810,4766373207468), powerIntervalFromScaled (19821572141/25697472000:ℚ) (5663337635106,5678059995737)⟩,⟨powerIntervalFromScaled (235280554132620491/500000000000000000:ℚ) (3329966749481,3335228803490), powerIntervalFromScaled (598510095557085881/1000000000000000000:ℚ) (4729450578839,4734538318696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063)⟩,⟨powerIntervalFromScaled (263208879316320491/500000000000000000:ℚ) (3921935982211,3927210671132), powerIntervalFromScaled (651701240002685881/1000000000000000000:ℚ) (5354879665467,5359684286438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5042562063833,5058351549936), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084)⟩,⟨powerIntervalFromScaled (217769976765270491/500000000000000000:ℚ) (2974709184943,2979892542991), powerIntervalFromScaled (569273831954785881/1000000000000000000:ℚ) (4396258781248,4401449779832)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (19821572141/25697472000:ℚ) (5663337635106,5678059995737), powerIntervalFromScaled (6484584173/6424368000:ℚ) (10205463962762,10206416119222)⟩,⟨powerIntervalFromScaled (52132381525331759/1000000000000000000:ℚ) (134469811646,135304403965), powerIntervalFromScaled (280678118244812769/500000000000000000:ℚ) (4307352005876,4312564539413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (308655278190212769/500000000000000000:ℚ) (4947712834923,4952714508422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263130394975812769/500000000000000000:ℚ) (3920230198747,3925505045649)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (6484584173/6424368000:ℚ) (10205463962762,10206416119222), powerIntervalFromScaled (32055101243/25697472000:ℚ) (16191784608933,16227618362564)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1237679590641/2500000000000:ℚ) (3585979245139,3591263876193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (434529073097/1000000000000:ℚ) (2964643216095,2969823489011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17221530983629,17264525844403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5987625844403/10000000000000:ℚ) (4732361256515,4737447942287)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (32055101243/25697472000:ℚ) (16191784608933,16227618362564), powerIntervalFromScaled (4130998061/3023232000:ℚ) (19750225718618,19811980805332)⟩,⟨powerIntervalFromScaled (71714453625458207/200000000000000000:ℚ) (2240031279816,2244848635018), powerIntervalFromScaled (799348118871285881/1000000000000000000:ℚ) (7213057992347,7216442446923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983)⟩,⟨powerIntervalFromScaled (59686769685538207/200000000000000000:ℚ) (1713770658219,1718116789565), powerIntervalFromScaled (742977988136385881/1000000000000000000:ℚ) (6483217655446,6487253286870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17221530983629,17264525844403), powerIntervalFromScaled (12041662493/8565824000:ℚ) (21011628912226,21083314885997)⟩,⟨powerIntervalFromScaled (92309381119378207/200000000000000000:ℚ) (3237325842419,3242572870735), powerIntervalFromScaled (926481526937785881/1000000000000000000:ℚ) (8945904774198,8947335745687)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (4130998061/3023232000:ℚ) (19750225718618,19811980805332), powerIntervalFromScaled (1172565589/822319104:ℚ) (21673594704886,21750633746229)⟩,⟨powerIntervalFromScaled (132265747734287449/200000000000000000:ℚ) (5470664157933,5475404476073), powerIntervalFromScaled (28617327817744279/31250000000000000:ℚ) (8795216088301,8796837536298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21143581854294,21216327281345)⟩,⟨powerIntervalFromScaled (121077448713147449/200000000000000000:ℚ) (4808930768887,4813988807249), powerIntervalFromScaled (26947620114981779/31250000000000000:ℚ) (8056778081791,8059278166608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (21011628912226,21083314885997), powerIntervalFromScaled (75400312139/51394944000:ℚ) (23060408034384,23148961624189)⟩,⟨powerIntervalFromScaled (157493811606447449/200000000000000000:ℚ) (7057228597156,7060761365182), powerIntervalFromScaled (32987102436369279/31250000000000000:ℚ) (10819870643667,10821096731111)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172565589/822319104:ℚ) (21673594704886,21750633746229), powerIntervalFromScaled (19085932897/12848736000:ℚ) (23694061483174,23788006085516)⟩,⟨powerIntervalFromScaled (98851954377086771/125000000000000000:ℚ) (7101020611271,7104512193473), powerIntervalFromScaled (533319045473065701/500000000000000000:ℚ) (10985258476050,10986742967534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21143581854294,21216327281345), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (92226793744686771/125000000000000000:ℚ) (6417595969092,6421684560475), powerIntervalFromScaled (508363442410915701/500000000000000000:ℚ) (10244574987198,10244930953444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (23060408034384,23148961624189), powerIntervalFromScaled (1963766233/1284873600:ℚ) (25212740458260,25319921040056)⟩,⟨powerIntervalFromScaled (116187120995811771/125000000000000000:ℚ) (8988409073475,8989785656974), powerIntervalFromScaled (609914793200065701/500000000000000000:ℚ) (13356884580176,13362445123386)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (19085932897/12848736000:ℚ) (23694061483174,23788006085516), powerIntervalFromScaled (158804227727/102789888000:ℚ) (25812343429438,25924867855161)⟩,⟨powerIntervalFromScaled (920011869209895661/1000000000000000000:ℚ) (8854925508341,8856471920634), powerIntervalFromScaled (1217661909048502759/1000000000000000000:ℚ) (13322324803598,13327821306899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206)⟩,⟨powerIntervalFromScaled (870522392105495661/1000000000000000000:ℚ) (8168758731939,8171131609637), powerIntervalFromScaled (1171857977153002759/1000000000000000000:ℚ) (12598671250810,12602857002382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (25212740458260,25319921040056), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27469392137511,27597015543048)⟩,⟨powerIntervalFromScaled (1071879766718495661/1000000000000000000:ℚ) (11063980539742,11065589290646), powerIntervalFromScaled (1384876677837202759/1000000000000000000:ℚ) (16068760611610,16079723603028)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (158804227727/102789888000:ℚ) (25812343429438,25924867855161), powerIntervalFromScaled (64745044001/41115955200:ℚ) (26908382881087,27030841135480)⟩,⟨powerIntervalFromScaled (1091596805160756299/1000000000000000000:ℚ) (11361672889025,11363758780698), powerIntervalFromScaled (125553549080133311/100000000000000000:ℚ) (13930169086060,13936810481638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26477042479922,26595566192361)⟩,⟨powerIntervalFromScaled (1046198081315656299/1000000000000000000:ℚ) (10679970342960,10680980688787), powerIntervalFromScaled (121200799648943311/100000000000000000:ℚ) (13232315391870,13237645713142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27469392137511,27597015543048), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28637070228669,28775613210308)⟩,⟨powerIntervalFromScaled (1257301675968056299/1000000000000000000:ℚ) (13958721946293,13965418074978), powerIntervalFromScaled (143001269828413311/100000000000000000:ℚ) (16837257444080,16849876653104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (64745044001/41115955200:ℚ) (26908382881087,27030841135480), powerIntervalFromScaled (82460496139/51394944000:ℚ) (28029134717120,28161964480455)⟩,⟨powerIntervalFromScaled (579189213820058537/500000000000000000:ℚ) (12388134810473,12391950314475), powerIntervalFromScaled (132844082220615211/100000000000000000:ℚ) (15123867290221,15132866800053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26477042479922,26595566192361), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474)⟩,⟨powerIntervalFromScaled (557622193761808537/500000000000000000:ℚ) (11721959174279,11724637532772), powerIntervalFromScaled (128733951730805211/100000000000000000:ℚ) (14447119826040,14454765056040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28637070228669,28775613210308), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29831104224613,29981041233022)⟩,⟨powerIntervalFromScaled (665623581199158537/500000000000000000:ℚ) (15170427707353,15179522019074), powerIntervalFromScaled (151034849746285211/100000000000000000:ℚ) (18232556336177,18248310320976)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (82460496139/51394944000:ℚ) (28029134717120,28161964480455), powerIntervalFromScaled (335958749107/205579776000:ℚ) (29174682346753,29318327500812)⟩,⟨powerIntervalFromScaled (1225028293664159881/1000000000000000000:ℚ) (13439883031443,13445597897886), powerIntervalFromScaled (1401270858891197333/1000000000000000000:ℚ) (16346589421280,16358145188959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716)⟩,⟨powerIntervalFromScaled (1184306277152759881/1000000000000000000:ℚ) (12794085564662,12798619507368), powerIntervalFromScaled (1362746384281597333/1000000000000000000:ℚ) (15696100409573,15706279183977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29831104224613,29981041233022), powerIntervalFromScaled (11523532303/6852659200:ℚ) (31051583175558,31213395309670)⟩,⟨powerIntervalFromScaled (1405225244413459881/1000000000000000000:ℚ) (16413826714147,16425526966590), powerIntervalFromScaled (1590777639776997333/1000000000000000000:ℚ) (19663852149927,19682981745441)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (335958749107/205579776000:ℚ) (29174682346753,29318327500812), powerIntervalFromScaled (135606852553/82231910400:ℚ) (29756780304143,29906001526024)⟩,⟨powerIntervalFromScaled (1315887061877673317/1000000000000000000:ℚ) (14916136240336,14924715313349), powerIntervalFromScaled (1414607269166360869/1000000000000000000:ℚ) (16573696998209,16585742383318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716), powerIntervalFromScaled (337086078367/205579776000:ℚ) (29388521183629,29534208561692)⟩,⟨powerIntervalFromScaled (1277725237013573317/1000000000000000000:ℚ) (14290224730435,14297562434120), powerIntervalFromScaled (1377427972733160869/1000000000000000000:ℚ) (15943023213545,15953720199551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (31051583175558,31213395309670), powerIntervalFromScaled (348856306271/205579776000:ℚ) (31671766968202,31839699132095)⟩,⟨powerIntervalFromScaled (1503577144758173317/1000000000000000000:ℚ) (18113611039713,18129091620569), powerIntervalFromScaled (1607977029773460869/1000000000000000000:ℚ) (19974299083919,19994181056458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (135606852553/82231910400:ℚ) (29756780304143,29906001526024), powerIntervalFromScaled (171037756829/102789888000:ℚ) (30345107920198,30500018471045)⟩,⟨powerIntervalFromScaled (1349741571605274001/1000000000000000000:ℚ) (15478390355378,15488116866929), powerIntervalFromScaled (725150758206773523/500000000000000000:ℚ) (17186346071897,17199734454566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (29388521183629,29534208561692), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501)⟩,⟨powerIntervalFromScaled (1312915659553874001/1000000000000000000:ℚ) (14867099487652,14875579918834), powerIntervalFromScaled (707252691679573523/500000000000000000:ℚ) (16571958250276,16583999869733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348856306271/205579776000:ℚ) (31671766968202,31839699132095), powerIntervalFromScaled (88001660863/51394944000:ℚ) (32298594786184,32472769710241)⟩,⟨powerIntervalFromScaled (1541240238011174001/1000000000000000000:ℚ) (18778283080417,18795305682662), powerIntervalFromScaled (823788320166573523/500000000000000000:ℚ) (20694831435259,20716486264377)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (171037756829/102789888000:ℚ) (30345107920198,30500018471045), powerIntervalFromScaled (690267791867/411159552000:ℚ) (30939675273772,31100389168573)⟩,⟨powerIntervalFromScaled (1383557021865084909/1000000000000000000:ℚ) (16046461679565,16057377392439), powerIntervalFromScaled (371491465421505251/250000000000000000:ℚ) (17805397674269,17820175061777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30599255735899,30756640383982)⟩,⟨powerIntervalFromScaled (1348104367273284909/1000000000000000000:ℚ) (15451049990285,15460720016556), powerIntervalFromScaled (362897745806730251/250000000000000000:ℚ) (17208608376675,17222046160420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (32298594786184,32472769710241), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32932077389621,33112618612330)⟩,⟨powerIntervalFromScaled (1578905708463684909/1000000000000000000:ℚ) (19450456556950,19469073072738), powerIntervalFromScaled (421797201515430251/250000000000000000:ℚ) (21423547933119,21447032540875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (690267791867/411159552000:ℚ) (30939675273772,31100389168573), powerIntervalFromScaled (348192278209/205579776000:ℚ) (31540492370092,31707124373136)⟩,⟨powerIntervalFromScaled (354332934241354767/250000000000000000:ℚ) (16620213025246,16632359248852), powerIntervalFromScaled (380399616983986213/250000000000000000:ℚ) (18430711450403,18446923388374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30599255735899,30756640383982), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109)⟩,⟨powerIntervalFromScaled (345822445794529767/250000000000000000:ℚ) (16041947186763,16052853333372), powerIntervalFromScaled (372170760058311213/250000000000000000:ℚ) (17852842494155,17867727630295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32932077389621,33112618612330), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33572225459945,33759257323025)⟩,⟨powerIntervalFromScaled (404142987137579767/250000000000000000:ℚ) (20130006469958,20150268429700), powerIntervalFromScaled (431702940731211213/250000000000000000:ℚ) (22160321043758,22185691991042)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (348192278209/205579776000:ℚ) (31540492370092,31707124373136), powerIntervalFromScaled (702501320969/411159552000:ℚ) (32147569141947,32320234762341)⟩,⟨powerIntervalFromScaled (725532041161186927/500000000000000000:ℚ) (17199510479861,17212928069938), powerIntervalFromScaled (1557197543563742107/1000000000000000000:ℚ) (19062150234225,19079841805777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458)⟩,⟨powerIntervalFromScaled (709235185187386927/500000000000000000:ℚ) (16639665515331,16651853964148), powerIntervalFromScaled (1525779866675442107/1000000000000000000:ℚ) (18504532879287,18520916211634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33572225459945,33759257323025), powerIntervalFromScaled (72291530999/41115955200:ℚ) (34219049601177,34412697244764)⟩,⟨powerIntervalFromScaled (827118695653836927/500000000000000000:ℚ) (20816810812134,20838769383682), powerIntervalFromScaled (1766443791806042107/1000000000000000000:ℚ) (22905026155874,22932339641006)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (702501320969/411159552000:ℚ) (32147569141947,32320234762341), powerIntervalFromScaled (8857726069/5139494400:ℚ) (32760915450836,32939730938096)⟩,⟨powerIntervalFromScaled (742376231338610057/500000000000000000:ℚ) (17784223227909,17798952586379), powerIntervalFromScaled (1592761340421706491/1000000000000000000:ℚ) (19699579879998,19718795705035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643)⟩,⟨powerIntervalFromScaled (726822315153810057/500000000000000000:ℚ) (17244082697544,17257599286177), powerIntervalFromScaled (1562879817276406491/1000000000000000000:ℚ) (19163554990003,19181487016677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (34219049601177,34412697244764), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34872560341159,35072949699065)⟩,⟨powerIntervalFromScaled (845950254300110057/500000000000000000:ℚ) (21510750409017,21534456396968), powerIntervalFromScaled (1806083216518606491/1000000000000000000:ℚ) (23657541428966,23686853286431)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (8857726069/5139494400:ℚ) (32760915450836,32939730938096), powerIntervalFromScaled (714734850071/411159552000:ℚ) (33380541088097,33565623427794)⟩,⟨powerIntervalFromScaled (1518395320423475209/1000000000000000000:ℚ) (18374223387216,18390304462160), powerIntervalFromScaled (1628288151940901391/1000000000000000000:ℚ) (20342869106984,20363653341635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711)⟩,⟨powerIntervalFromScaled (1488811101106575209/1000000000000000000:ℚ) (17855079549298,17869969770349), powerIntervalFromScaled (1599981287332601391/1000000000000000000:ℚ) (19829787287787,19849318159970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34872560341159,35072949699065), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35532768132754,35740025927798)⟩,⟨powerIntervalFromScaled (1729559809455775209/1000000000000000000:ℚ) (22211708772061,22237212617173), powerIntervalFromScaled (1845728401941301391/1000000000000000000:ℚ) (24417747653098,24449113352413)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (714734850071/411159552000:ℚ) (33380541088097,33565623427794), powerIntervalFromScaled (84446262629/48371712000:ℚ) (33692711695747,33880971560093)⟩,⟨powerIntervalFromScaled (24472797435400331/15625000000000000:ℚ) (19223939785484,19242015366742), powerIntervalFromScaled (163208119883708169/100000000000000000:ℚ) (20411932281947,20432886659919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711), powerIntervalFromScaled (715126540087/411159552000:ℚ) (33420433271997,33605920915302)⟩,⟨powerIntervalFromScaled (48069883058303787/31250000000000000:ℚ) (18724994297675,18741892004809), powerIntervalFromScaled (160457613435798169/100000000000000000:ℚ) (19912792485457,19932524839053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35532768132754,35740025927798), powerIntervalFromScaled (49244466393/27410636800:ℚ) (35865386669215,36076126449188)⟩,⟨powerIntervalFromScaled (55671304385353787/31250000000000000:ℚ) (23189608614572,23217673705117), powerIntervalFromScaled (185159668774658169/100000000000000000:ℚ) (24530912251079,24562586630412)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (84446262629/48371712000:ℚ) (33692711695747,33880971560093), powerIntervalFromScaled (360425807311/205579776000:ℚ) (34006455776007,34197922685475)⟩,⟨powerIntervalFromScaled (791604097400017077/500000000000000000:ℚ) (19527708542124,19546510411677), powerIntervalFromScaled (412412461197241017/250000000000000000:ℚ) (20732774262809,20754523463084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (33420433271997,33605920915302), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502)⟩,⟨powerIntervalFromScaled (777990176212517077/500000000000000000:ℚ) (19040450420482,19058090637401), powerIntervalFromScaled (405739061097916017/250000000000000000:ℚ) (20245910778075,20266456717788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49244466393/27410636800:ℚ) (35865386669215,36076126449188), powerIntervalFromScaled (185454333269/102789888000:ℚ) (36199683355027,36413937094427)⟩,⟨powerIntervalFromScaled (900237846073417077/500000000000000000:ℚ) (23550625736109,23579651540044), powerIntervalFromScaled (467812821421041017/250000000000000000:ℚ) (24911125517743,24943842501327)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (360425807311/205579776000:ℚ) (34006455776007,34197922685475), powerIntervalFromScaled (289563998759/164463820800:ℚ) (34321774533545,34516478099419)⟩,⟨powerIntervalFromScaled (200018167667466471/125000000000000000:ℚ) (19832749026415,19852287079126), powerIntervalFromScaled (1667208090796835531/1000000000000000000:ℚ) (21054989001760,21077543628636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502), powerIntervalFromScaled (721427214449/411159552000:ℚ) (34065679703978,34257753500383)⟩,⟨powerIntervalFromScaled (196715240847766471/125000000000000000:ℚ) (19357508348661,19375902436454), powerIntervalFromScaled (1641335630893235531/1000000000000000000:ℚ) (20580742990552,20602114664471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (36199683355027,36413937094427), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36535659476228,36753459246894)⟩,⟨powerIntervalFromScaled (227433512405216471/125000000000000000:ℚ) (23913356553885,23943355667906), powerIntervalFromScaled (1890906205544335531/1000000000000000000:ℚ) (25293173002330,25326946048386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (289563998759/164463820800:ℚ) (34321774533545,34516478099419), powerIntervalFromScaled (726968379173/411159552000:ℚ) (34638669168847,34836639092960)⟩,⟨powerIntervalFromScaled (404267573085601909/250000000000000000:ℚ) (20139046191660,20159330265328), powerIntervalFromScaled (1684755739439526737/1000000000000000000:ℚ) (21378561119851,21401931719914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (34065679703978,34257753500383), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982)⟩,⟨powerIntervalFromScaled (397865202346426909/250000000000000000:ℚ) (19676154180603,19695313456737), powerIntervalFromScaled (1659714108841726737/1000000000000000000:ℚ) (20917274987428,20939484500181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36535659476228,36753459246894), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36873316314389,37094694285220)⟩,⟨powerIntervalFromScaled (459614696652676909/250000000000000000:ℚ) (24277787367286,24308772342166), powerIntervalFromScaled (1910561258665526737/1000000000000000000:ℚ) (25677040751395,25711883272448)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (726968379173/411159552000:ℚ) (34638669168847,34836639092960), powerIntervalFromScaled (1460053522897/822319104000:ℚ) (34957140878248,35158406952724)⟩,⟨powerIntervalFromScaled (816991433351268249/500000000000000000:ℚ) (20446585142069,20467625017448), powerIntervalFromScaled (1702292595489590491/1000000000000000000:ℚ) (21703475387231,21727672449348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34717610255046,34916395951337)⟩,⟨powerIntervalFromScaled (804598415332518249/500000000000000000:ℚ) (19996374170895,20016309909191), powerIntervalFromScaled (1678091495350890491/1000000000000000000:ℚ) (21255492787137,21278552199843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36873316314389,37094694285220), powerIntervalFromScaled (751268344619/411159552000:ℚ) (37212655146641,37437643583320)⟩,⟨powerIntervalFromScaled (928723790628368249/500000000000000000:ℚ) (24643904614379,24675887954949), powerIntervalFromScaled (1930216258549190491/1000000000000000000:ℚ) (26062714948555,26098640311390)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460053522897/822319104000:ℚ) (34957140878248,35158406952724), powerIntervalFromScaled (183271285931/102789888000:ℚ) (35277190853959,35481782960956)⟩,⟨powerIntervalFromScaled (103180180331948183/62500000000000000:ℚ) (20755351129211,20777156530037), powerIntervalFromScaled (42995461646704373/25000000000000000:ℚ) (22029716719654,22054750674969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34717610255046,34916395951337), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532)⟩,⟨powerIntervalFromScaled (101683113936935683/62500000000000000:ℚ) (20318154726316,20338878156932), powerIntervalFromScaled (42411690240644373/25000000000000000:ℚ) (21595382558093,21619303888315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (37212655146641,37437643583320), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37553677245715,37782308510432)⟩,⟨powerIntervalFromScaled (117277144509404433/62500000000000000:ℚ) (25011694868661,25044689033797), powerIntervalFromScaled (48746775520394373/25000000000000000:ℚ) (26450181911306,26487203436923)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (183271285931/102789888000:ℚ) (35277190853959,35481782960956), powerIntervalFromScaled (1472287051999/822319104000:ℚ) (35598820284107,35806768395562)⟩,⟨powerIntervalFromScaled (208471271376945447/125000000000000000:ℚ) (21065329548563,21087910141577), powerIntervalFromScaled (868666579802339859/500000000000000000:ℚ) (22357270175169,22383151397100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732)⟩,⟨powerIntervalFromScaled (205582452579520447/125000000000000000:ℚ) (20641482401960,20663004711374), powerIntervalFromScaled (857421136460839859/500000000000000000:ℚ) (21936930614952,21961725836654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37553677245715,37782308510432), powerIntervalFromScaled (252523006327/137053184000:ℚ) (37896383879973,38128690431152)⟩,⟨powerIntervalFromScaled (236927351273895447/125000000000000000:ℚ) (25381144835935,25415162238545), powerIntervalFromScaled (984762681581839859/500000000000000000:ℚ) (26839428087985,26877559051562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (1472287051999/822319104000:ℚ) (35598820284107,35806768395562), powerIntervalFromScaled (29568076331/16446382080:ℚ) (35922030352758,36133364530133)⟩,⟨powerIntervalFromScaled (842322274291397933/500000000000000000:ℚ) (21376505936241,21399871331219), powerIntervalFromScaled (1754836487793710239/1000000000000000000:ℚ) (22686120950862,22712859755104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220)⟩,⟨powerIntervalFromScaled (831193029869347933/500000000000000000:ℚ) (20966343897540,20988676228537), powerIntervalFromScaled (1733215308502410239/1000000000000000000:ℚ) (22280123414973,22305804458479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (37896383879973,38128690431152), powerIntervalFromScaled (380359678081/205579776000:ℚ) (38240776313440,38476790705464)⟩,⟨powerIntervalFromScaled (957200454084697933/500000000000000000:ℚ) (25752241351296,25787294358310), powerIntervalFromScaled (1989179105326810239/1000000000000000000:ℚ) (27230440054792,27269693685643)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (29568076331/16446382080:ℚ) (35922030352758,36133364530133), powerIntervalFromScaled (1484520581101/822319104000:ℚ) (36246822239953,36461572633984)⟩,⟨powerIntervalFromScaled (5317205764565719/3125000000000000:ℚ) (21688865965775,21713025715558), powerIntervalFromScaled (443082065889003127/250000000000000000:ℚ) (23016254379759,23043861024289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440)⟩,⟨powerIntervalFromScaled (10500681114153313/6250000000000000:ℚ) (21292726053795,21315879505455), powerIntervalFromScaled (437896635400403127/250000000000000000:ℚ) (22624947554547,22651526306506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (38240776313440,38476790705464), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38586855805840,38826610688783)⟩,⟨powerIntervalFromScaled (1510453469319711/781250000000000:ℚ) (26124971376199,26161072308562), powerIntervalFromScaled (502208017258978127/250000000000000000:ℚ) (27623204512951,27663593994496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (1484520581101/822319104000:ℚ) (36246822239953,36461572633984), powerIntervalFromScaled (372659336413/205579776000:ℚ) (36573197121735,36791393972181)⟩,⟨powerIntervalFromScaled (42958847193613559/25000000000000000:ℚ) (22002395445059,22027359045585), powerIntervalFromScaled (894904150999667961/500000000000000000:ℚ) (23347655927819,23376140612896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027)⟩,⟨powerIntervalFromScaled (42445705399303559/25000000000000000:ℚ) (21620615849041,21644601476728), powerIntervalFromScaled (884977899691967961/500000000000000000:ℚ) (22971389765829,22998878069180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38586855805840,38826610688783), powerIntervalFromScaled (63918335877/34263296000:ℚ) (38934623612623,39178151731983)⟩,⟨powerIntervalFromScaled (48808931108331059/25000000000000000:ℚ) (26499321995656,26536483128319), powerIntervalFromScaled (1014242038989767961/500000000000000000:ℚ) (28017708285952,28059246755680)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (372659336413/205579776000:ℚ) (36573197121735,36791393972181), powerIntervalFromScaled (1496754110203/822319104000:ℚ) (36901156170181,37122829805576)⟩,⟨powerIntervalFromScaled (173518850813785571/100000000000000000:ℚ) (22317080313356,22342857203696), powerIntervalFromScaled (903638210090217129/500000000000000000:ℚ) (23680311191023,23709684059203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852)⟩,⟨powerIntervalFromScaled (171554361437845571/100000000000000000:ℚ) (21950000395861,21974829211219), powerIntervalFromScaled (894161455454017129/500000000000000000:ℚ) (23319436913513,23347846567448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (38934623612623,39178151731983), powerIntervalFromScaled (154034073541/82231910400:ℚ) (39284080985005,39531415181433)⟩,⟨powerIntervalFromScaled (197133115722665571/100000000000000000:ℚ) (26875280415489,26913513977407), powerIntervalFromScaled (1024067478883067129/500000000000000000:ℚ) (28413938316870,28456638866309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1496754110203/822319104000:ℚ) (36901156170181,37122829805576), powerIntervalFromScaled (751435437377/411159552000:ℚ) (37230700553430,37455881390838)⟩,⟨powerIntervalFromScaled (1752009537922290071/1000000000000000000:ℚ) (22632906638448,22659506200841), powerIntervalFromScaled (228091554633544777/125000000000000000:ℚ) (24014205892571,24044477028717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053)⟩,⟨powerIntervalFromScaled (1733255016724490071/1000000000000000000:ℚ) (22280866937888,22306549908833), powerIntervalFromScaled (225835963386232277/125000000000000000:ℚ) (23669075991692,23698418751634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (39284080985005,39531415181433), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39635229169990,39886402379030)⟩,⟨powerIntervalFromScaled (1990302019404690071/1000000000000000000:ℚ) (27252833959720,27292152133849), powerIntervalFromScaled (258473066985944777/125000000000000000:ℚ) (28811881665791,28855757340482)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (751435437377/411159552000:ℚ) (37230700553430,37455881390838), powerIntervalFromScaled (301797527861/164463820800:ℚ) (37561831435713,37790549980480)⟩,⟨powerIntervalFromScaled (884408405461168967/500000000000000000:ℚ) (22949860613850,22977292173741), powerIntervalFromScaled (1842176173508362883/1000000000000000000:ℚ) (24349325880171,24380505311462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073)⟩,⟨powerIntervalFromScaled (875481133971668967/500000000000000000:ℚ) (22613202846727,22639750897444), powerIntervalFromScaled (1825050020667662883/1000000000000000000:ℚ) (24020294120857,24050581698425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39635229169990,39886402379030), powerIntervalFromScaled (258823680689/137053184000:ℚ) (39988069410411,40243114662233)⟩,⟨powerIntervalFromScaled (1004634836289168967/500000000000000000:ℚ) (27631970067999,27672384991295), powerIntervalFromScaled (2087432641683662883/1000000000000000000:ℚ) (29211525507316,29256589306782)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793)⟩ ![
    ⟨⟨powerIntervalFromScaled (301797527861/164463820800:ℚ) (37561831435713,37790549980480), powerIntervalFromScaled (3024092043161/1644638208000:ℚ) (37727992176754,37958491042227)⟩,⟨powerIntervalFromScaled (1793791619780429183/1000000000000000000:ℚ) (23423382590442,23452068866961), powerIntervalFromScaled (921386437060465059/500000000000000000:ℚ) (24360815110793,24392025800447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37563126768062,37791859178441)⟩,⟨powerIntervalFromScaled (1776846671734929183/1000000000000000000:ℚ) (23101775840450,23129608417390), powerIntervalFromScaled (913054843871165059/500000000000000000:ℚ) (24040611941338,24070954403819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (39988069410411,40243114662233), powerIntervalFromScaled (311218484263/164463820800:ℚ) (40165124438661,40422118127687)⟩,⟨powerIntervalFromScaled (2036415417250229183/1000000000000000000:ℚ) (28177421682422,28219427600319), powerIntervalFromScaled (1044567791333465059/500000000000000000:ℚ) (29246244634910,29291412026772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (3024092043161/1644638208000:ℚ) (37727992176754,37958491042227), powerIntervalFromScaled (94694025241/51394944000:ℚ) (37894549977384,38126836822896)⟩,⟨powerIntervalFromScaled (1802226236777693181/1000000000000000000:ℚ) (23583986141607,23613101126526), powerIntervalFromScaled (1851443299452130489/1000000000000000000:ℚ) (24527952209059,24559618504658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37563126768062,37791859178441), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695)⟩,⟨powerIntervalFromScaled (1785739695908493181/1000000000000000000:ℚ) (23270387258988,23298666612685), powerIntervalFromScaled (1835245533432030489/1000000000000000000:ℚ) (24216003750474,24246821029332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (40165124438661,40422118127687), powerIntervalFromScaled (48726336203/25697472000:ℚ) (40342602944954,40601553364095)⟩,⟨powerIntervalFromScaled (2045939462968393181/1000000000000000000:ℚ) (28369583016756,28412153080993), powerIntervalFromScaled (2098914953572030489/1000000000000000000:ℚ) (29445874022354,29491638205177)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180)⟩ ![
    ⟨⟨powerIntervalFromScaled (94694025241/51394944000:ℚ) (37894549977384,38126836822896), powerIntervalFromScaled (3036325572263/1644638208000:ℚ) (38061504982046,38295587477898)⟩,⟨powerIntervalFromScaled (90532867360444779/50000000000000000:ℚ) (23744866293751,23774412306405), powerIntervalFromScaled (465027632288132311/250000000000000000:ℚ) (24695385295332,24727509650276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37905879979630,38138288574961)⟩,⟨powerIntervalFromScaled (89731581090914779/50000000000000000:ℚ) (23439361640414,23468090499793), powerIntervalFromScaled (461095159714707311/250000000000000000:ℚ) (24391780429842,24423075404691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (40342602944954,40601553364095), powerIntervalFromScaled (520797698559/274106368000:ℚ) (40520505083485,40781420537405)⟩,⟨powerIntervalFromScaled (102773132198294779/50000000000000000:ℚ) (28562135745002,28605272987562), powerIntervalFromScaled (527173458775807311/250000000000000000:ℚ) (29645918555320,29692282728261)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (3036325572263/1644638208000:ℚ) (38061504982046,38295587477898), powerIntervalFromScaled (1521221168407/822319104000:ℚ) (38228857334943,38464743162387)⟩,⟨powerIntervalFromScaled (1819084930857318233/1000000000000000000:ℚ) (23906021362538,23936000715153), powerIntervalFromScaled (46719363539652941/25000000000000000:ℚ) (24863112649176,24895697509686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37905879979630,38138288574961), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078)⟩,⟨powerIntervalFromScaled (1803522430615718233/1000000000000000000:ℚ) (23608697448943,23637878537443), powerIntervalFromScaled (46337874596380441/25000000000000000:ℚ) (24567940417941,24599715962929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (40520505083485,40781420537405), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40698831008190,40961719813294)⟩,⟨powerIntervalFromScaled (2064984941001218233/1000000000000000000:ℚ) (28755078335328,28798785782425), powerIntervalFromScaled (52961805166920441/25000000000000000:ℚ) (29846376675248,29893344031720)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184)⟩ ![
    ⟨⟨powerIntervalFromScaled (1521221168407/822319104000:ℚ) (38228857334943,38464743162387), powerIntervalFromScaled (609711820273/328927641600:ℚ) (38396607180042,38634304031266)⟩,⟨powerIntervalFromScaled (114219310475526969/62500000000000000:ℚ) (24067449670883,24097864668578), powerIntervalFromScaled (75097412609034771/40000000000000000:ℚ) (25031132557359,25064180362478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078), powerIntervalFromScaled (507204286141/274106368000:ℚ) (38250319025282,38486436362598)⟩,⟨powerIntervalFromScaled (113275756471945719/62500000000000000:ℚ) (23778393156107,23808029191681), powerIntervalFromScaled (74505941934362771/40000000000000000:ℚ) (24744482160525,24776741144330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40698831008190,40961719813294), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40877580872755,41142451357168)⟩,⟨powerIntervalFromScaled (129656645933320719/62500000000000000:ℚ) (28948409262566,28992689934647), powerIntervalFromScaled (85130001912642771/40000000000000000:ℚ) (30047246830191,30094820557864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (609711820273/328927641600:ℚ) (38396607180042,38634304031266), powerIntervalFromScaled (763668966479/411159552000:ℚ) (38564754661070,38804270239188)⟩,⟨powerIntervalFromScaled (1835929437448828271/1000000000000000000:ℚ) (24229149548875,24260002489667), powerIntervalFromScaled (943046414326356199/500000000000000000:ℚ) (25199443313774,25232956495370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (38250319025282,38486436362598), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791)⟩,⟨powerIntervalFromScaled (1821300621972828271/1000000000000000000:ℚ) (23948447240674,23978540935789), powerIntervalFromScaled (935890656206506199/500000000000000000:ℚ) (24921404110525,24954149396361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40877580872755,41142451357168), powerIntervalFromScaled (26197401787/13705318400:ℚ) (41056754830608,41323615334166)⟩,⟨powerIntervalFromScaled (2084026806720128271/1000000000000000000:ℚ) (29142127008153,29186983919896), powerIntervalFromScaled (1069013669075256199/500000000000000000:ℚ) (30248527474754,30296710755553)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (763668966479/411159552000:ℚ) (38564754661070,38804270239188), powerIntervalFromScaled (3060792630467/1644638208000:ℚ) (38733299921521,38974641940552)⟩,⟨powerIntervalFromScaled (461086580116399597/250000000000000000:ℚ) (24391119333709,24422412508514), powerIntervalFromScaled (947373530277170263/500000000000000000:ℚ) (25368043219370,25402024202137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38596445164624,38836303896640)⟩,⟨powerIntervalFromScaled (457546991831749597/250000000000000000:ℚ) (24118858188580,24149412250220), powerIntervalFromScaled (940456628081570263/500000000000000000:ℚ) (25098704727973,25131939173580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (41056754830608,41323615334166), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41236353034927,41505211909156)⟩,⟨powerIntervalFromScaled (523386584354849597/250000000000000000:ℚ) (29336230060058,29381666220376), powerIntervalFromScaled (1073902028707370263/500000000000000000:ℚ) (30450217070025,30499013080127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (3060792630467/1644638208000:ℚ) (38733299921521,38974641940552), powerIntervalFromScaled (1533454697509/822319104000:ℚ) (38902243104650,39145419289507)⟩,⟨powerIntervalFromScaled (37055191936906743/20000000000000000:ℚ) (24553357369616,24585093062251), powerIntervalFromScaled (951698994862016839/500000000000000000:ℚ) (25536930582072,25571381783527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38596445164624,38836303896640), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849)⟩,⟨powerIntervalFromScaled (36781482423112743/20000000000000000:ℚ) (24289624492833,24320641622496), powerIntervalFromScaled (945022179929116839/500000000000000000:ℚ) (25276382479914,25310108937566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41236353034927,41505211909156), powerIntervalFromScaled (789072390791/411159552000:ℚ) (41416375638640,41687241246740)⟩,⟨powerIntervalFromScaled (42061298163718743/20000000000000000:ℚ) (29530716912717,29576735324755), powerIntervalFromScaled (1078790092723666839/500000000000000000:ℚ) (30652314083503,30701725993341)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609)⟩ ![
    ⟨⟨powerIntervalFromScaled (1533454697509/822319104000:ℚ) (38902243104650,39145419289507), powerIntervalFromScaled (3073026159569/1644638208000:ℚ) (39071584353481,39316602439953)⟩,⟨powerIntervalFromScaled (1861169246872868679/1000000000000000000:ℚ) (24715862007781,24748042494969), powerIntervalFromScaled (478011398765105017/250000000000000000:ℚ) (25706103716725,25741027547217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38944259652989,39187892527836)⟩,⟨powerIntervalFromScaled (1847959065096468679/1000000000000000000:ℚ) (24460744653442,24492227547144), powerIntervalFromScaled (474793650962180017/250000000000000000:ℚ) (25454435840338,25488657156835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (41416375638640,41687241246740), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41596822794421,41869703511252)⟩,⟨powerIntervalFromScaled (2112582500271868679/1000000000000000000:ℚ) (29725586066973,29772189728111), powerIntervalFromScaled (541838925547580017/250000000000000000:ℚ) (30854816989045,30904847963301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (3073026159569/1644638208000:ℚ) (39071584353481,39316602439953), powerIntervalFromScaled (4528151359/2418585600:ℚ) (39241323810802,39488191545543)⟩,⟨powerIntervalFromScaled (1869575250931256541/1000000000000000000:ℚ) (24878631606289,24911259157663), powerIntervalFromScaled (240086231945719879/125000000000000000:ℚ) (25875560945010,25910959807716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38944259652989,39187892527836), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744)⟩,⟨powerIntervalFromScaled (1856842780882056541/1000000000000000000:ℚ) (24632217177348,24664168525619), powerIntervalFromScaled (238537996073232379/125000000000000000:ℚ) (25632863290100,25667582306771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41596822794421,41869703511252), powerIntervalFromScaled (198055681993/102789888000:ℚ) (41777694654697,42052598866762)⟩,⟨powerIntervalFromScaled (2122099095025256541/1000000000000000000:ℚ) (29920836030004,29968027931854), powerIntervalFromScaled (272141323460957379/125000000000000000:ℚ) (31057724266787,31108377464395)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (4528151359/2418585600:ℚ) (39241323810802,39488191545543), powerIntervalFromScaled (3085259688671/1644638208000:ℚ) (39411461619168,39660186759680)⟩,⟨powerIntervalFromScaled (1877977589500063287/1000000000000000000:ℚ) (25041664530047,25074741408148), powerIntervalFromScaled (1929330750345753797/1000000000000000000:ℚ) (26045300595395,26081176886324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432)⟩,⟨powerIntervalFromScaled (1865725250338663287/1000000000000000000:ℚ) (24804040578338,24836463066227), powerIntervalFromScaled (1917432434620953797/1000000000000000000:ℚ) (25811663316852,25846882869553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (41777694654697,42052598866762), powerIntervalFromScaled (12700766345/6578552832:ℚ) (41958991371644,42235927477075)⟩,⟨powerIntervalFromScaled (2131614673889563287/1000000000000000000:ℚ) (30116465315265,30164248443676), powerIntervalFromScaled (2186904822085253797/1000000000000000000:ℚ) (31261034403103,31312312977247)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (3085259688671/1644638208000:ℚ) (39411461619168,39660186759680), powerIntervalFromScaled (1545688226611/822319104000:ℚ) (39581997920904,39832588235523)⟩,⟨powerIntervalFromScaled (1886376243154522763/1000000000000000000:ℚ) (25204959150708,25238487610994), powerIntervalFromScaled (242246032326029301/125000000000000000:ℚ) (26215321003055,26251677111049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482)⟩,⟨powerIntervalFromScaled (1874606455385122763/1000000000000000000:ℚ) (24976213376967,25009109684038), powerIntervalFromScaled (240819997825516801/125000000000000000:ℚ) (25990834414961,26026557334072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (41958991371644,42235927477075), powerIntervalFromScaled (265124355051/137053184000:ℚ) (42140713097191,42419689505732)⟩,⟨powerIntervalFromScaled (2141129218402122763/1000000000000000000:ℚ) (30312472442413,30360849777468), powerIntervalFromScaled (274584798203641801/125000000000000000:ℚ) (31464745890523,31516652988637)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (1545688226611/822319104000:ℚ) (39581997920904,39832588235523), powerIntervalFromScaled (3097493217773/1644638208000:ℚ) (39752932858101,40005396125983)⟩,⟨powerIntervalFromScaled (1894771192565727341/1000000000000000000:ℚ) (25368513846631,25402496137477), powerIntervalFromScaled (243325294957731947/125000000000000000:ℚ) (26385620509800,26422458816537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200)⟩,⟨powerIntervalFromScaled (1883486378033227341/1000000000000000000:ℚ) (25148734100507,25182106900845), powerIntervalFromScaled (241960824160444447/125000000000000000:ℚ) (26170375085438,26206604195865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (42140713097191,42419689505732), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42322859983022,42603885116012)⟩,⟨powerIntervalFromScaled (2150642710194427341/1000000000000000000:ℚ) (30508855937268,30557830453287), powerIntervalFromScaled (275806407333094447/125000000000000000:ℚ) (31668857227678,31721395991443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3097493217773/1644638208000:ℚ) (39752932858101,40005396125983), powerIntervalFromScaled (775902495581/411159552000:ℚ) (39924266572622,40178610583728)⟩,⟨powerIntervalFromScaled (1903162418498198077/1000000000000000000:ℚ) (25532327002782,25566765365483), powerIntervalFromScaled (97761651645818557/50000000000000000:ℚ) (26556197464036,26593520344029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614)⟩,⟨powerIntervalFromScaled (1892365000385198077/1000000000000000000:ℚ) (25321601282847,25355453245053), powerIntervalFromScaled (97240612375248557/50000000000000000:ℚ) (26350283835879,26387021957054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42322859983022,42603885116012), powerIntervalFromScaled (399261701167/205579776000:ℚ) (42505432180571,42788514470932)⟩,⟨powerIntervalFromScaled (2160155130990298077/1000000000000000000:ℚ) (30705614331732,30755188997271), powerIntervalFromScaled (110811171081838557/50000000000000000:ℚ) (31873366919251,31926540484597)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (775902495581/411159552000:ℚ) (39924266572622,40178610583728), powerIntervalFromScaled (24877813975/13157105664:ℚ) (40095999206100,40352231761180)⟩,⟨powerIntervalFromScaled (955774950905411509/500000000000000000:ℚ) (25696397010706,25731293679480), powerIntervalFromScaled (981930128940208497/500000000000000000:ℚ) (26727050220672,26764860041274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478)⟩,⟨powerIntervalFromScaled (950621152317311509/500000000000000000:ℚ) (25494813464450,25529147251644), powerIntervalFromScaled (976968463105108497/500000000000000000:ℚ) (26530559180381,26567809126258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (42505432180571,42788514470932), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42688429841029,42973577733248)⟩,⟨powerIntervalFromScaled (1084833231302861509/500000000000000000:ℚ) (30902746163742,30952923941594), powerIntervalFromScaled (1112997427543608497/500000000000000000:ℚ) (32078273475901,32132084973005)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (24877813975/13157105664:ℚ) (40095999206100,40352231761180), powerIntervalFromScaled (1557921755713/822319104000:ℚ) (40268130899938,40526259810519)⟩,⟨powerIntervalFromScaled (1919933623454289053/1000000000000000000:ℚ) (25860722268425,25896079470420), powerIntervalFromScaled (1972484014161460011/1000000000000000000:ℚ) (26898177141075,26936476262480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270)⟩,⟨powerIntervalFromScaled (1910118273063889053/1000000000000000000:ℚ) (25668369192252,25703187462076), powerIntervalFromScaled (1963060610436560011/1000000000000000000:ℚ) (26711199639476,26748964218534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42688429841029,42973577733248), powerIntervalFromScaled (9431455759/4837171200:ℚ) (42871853115344,43159075065456)⟩,⟨powerIntervalFromScaled (2179176686947189053/1000000000000000000:ℚ) (31100249977194,31151033824392), powerIntervalFromScaled (2235765539655160011/1000000000000000000:ℚ) (32283575414213,32338027967497)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (1557921755713/822319104000:ℚ) (40268130899938,40526259810519), powerIntervalFromScaled (3121960275977/1644638208000:ℚ) (40440661795312,40700694883683)⟩,⟨powerIntervalFromScaled (1928313564471758527/1000000000000000000:ℚ) (26025301180410,26061121135702), powerIntervalFromScaled (99055214073250433/50000000000000000:ℚ) (27069576593010,27108367368253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196)⟩,⟨powerIntervalFromScaled (1918992888045058527/1000000000000000000:ℚ) (25842267019628,25877572424242), powerIntervalFromScaled (98609164065815433/50000000000000000:ℚ) (26892203740075,26930485755314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (42871853115344,43159075065456), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43055702154218,43345006629794)⟩,⟨powerIntervalFromScaled (2188685786012358527/1000000000000000000:ℚ) (31298124321918,31349517189731), powerIntervalFromScaled (112276772803805433/50000000000000000:ℚ) (32489271256648,32544367984781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (3121960275977/1644638208000:ℚ) (40440661795312,40700694883683), powerIntervalFromScaled (195504815033/102789888000:ℚ) (40613592033172,40875537132368)⟩,⟨powerIntervalFromScaled (193668970599702663/100000000000000000:ℚ) (26190132157494,26226417079094), powerIntervalFromScaled (1989721039593147009/1000000000000000000:ℚ) (27241246950565,27280531725527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190)⟩,⟨powerIntervalFromScaled (192786613203782663/100000000000000000:ℚ) (26016505506297,26052300692385), powerIntervalFromScaled (1981304920075347009/1000000000000000000:ℚ) (27073570015388,27112372264331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43055702154218,43345006629794), powerIntervalFromScaled (33534336529/17131648000:ℚ) (43239977108111,43531372588242)⟩,⟨powerIntervalFromScaled (219819374188762663/100000000000000000:ℚ) (31496367753581,31548372587519), powerIntervalFromScaled (2255304585180547009/1000000000000000000:ℚ) (32695359531472,32751103547368)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388)⟩ ![
    ⟨⟨powerIntervalFromScaled (195504815033/102789888000:ℚ) (40613592033172,40875537132368), powerIntervalFromScaled (3134193805079/1644638208000:ℚ) (40786921754240,41050786708030)⟩,⟨powerIntervalFromScaled (486265507313627157/250000000000000000:ℚ) (26355213616833,26391965710687), powerIntervalFromScaled (999167134222198209/500000000000000000:ℚ) (27413186594108,27452967707517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914)⟩,⟨powerIntervalFromScaled (484184496897377157/250000000000000000:ℚ) (26191083218273,26227370827038), powerIntervalFromScaled (995212754016398209/500000000000000000:ℚ) (27255297004868,27294622279559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (43239977108111,43531372588242), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43424678127242,43718173102521)⟩,⟨powerIntervalFromScaled (551925134187102157/250000000000000000:ℚ) (31694978833658,31747598573471), powerIntervalFromScaled (1132536453946748209/500000000000000000:ℚ) (32901838772712,32958233183530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (3134193805079/1644638208000:ℚ) (40786921754240,41050786708030), powerIntervalFromScaled (314031056963/164463820800:ℚ) (40960651099013,41226443761885)⟩,⟨powerIntervalFromScaled (488357628889449851/250000000000000000:ℚ) (26520543981824,26557765446822), powerIntervalFromScaled (1003471974006124771/500000000000000000:ℚ) (27585393910214,27625673693644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759)⟩,⟨powerIntervalFromScaled (486402109333474851/250000000000000000:ℚ) (26365998727791,26402781394961), powerIntervalFromScaled (999772513299824771/500000000000000000:ℚ) (27437383254136,27477234341140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43424678127242,43718173102521), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43609805361589,43905408334097)⟩,⟨powerIntervalFromScaled (554301538214499851/250000000000000000:ℚ) (31893956129365,31947193709045), powerIntervalFromScaled (1137420202616724771/500000000000000000:ℚ) (33108707520090,33165755427233)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324)⟩ ![
    ⟨⟨powerIntervalFromScaled (314031056963/164463820800:ℚ) (40960651099013,41226443761885), powerIntervalFromScaled (3146427334181/1644638208000:ℚ) (41134780207763,41402508444910)⟩,⟨powerIntervalFromScaled (490448786577324211/250000000000000000:ℚ) (26686121682064,26723814710037), powerIntervalFromScaled (251943757298116503/125000000000000000:ℚ) (27757867291616,27798648069496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848)⟩,⟨powerIntervalFromScaled (488619365997674211/250000000000000000:ℚ) (26541250613245,26578530969072), powerIntervalFromScaled (251082932159841503/125000000000000000:ℚ) (27619827314932,27660206995335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43609805361589,43905408334097), powerIntervalFromScaled (107939944329/54821273600:ℚ) (43795358960888,44093078444183)⟩,⟨powerIntervalFromScaled (556677643141724211/250000000000000000:ℚ) (32093298213610,32147156561391), powerIntervalFromScaled (285575882289029003/125000000000000000:ℚ) (33315964318989,33373668818104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (3146427334181/1644638208000:ℚ) (41134780207763,41402508444910), powerIntervalFromScaled (788136024683/411159552000:ℚ) (41309309220540,41578980907843)⟩,⟨powerIntervalFromScaled (985077951499706227/500000000000000000:ℚ) (26851945153285,26890111929013), powerIntervalFromScaled (506038144936040509/250000000000000000:ℚ) (27930605137145,27971889226753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035)⟩,⟨powerIntervalFromScaled (981672525182406227/500000000000000000:ℚ) (26716837459132,26754618128391), powerIntervalFromScaled (504445195415840509/250000000000000000:ℚ) (27802627745045,27843538794453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (43795358960888,44093078444183), powerIntervalFromScaled (405562375529/205579776000:ℚ) (43981339074640,44281183593733)⟩,⟨powerIntervalFromScaled (1118106889155956227/500000000000000000:ℚ) (32293003664933,32347485703291), powerIntervalFromScaled (573593212083290509/250000000000000000:ℚ) (33523607720374,33581971901352)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569)⟩ ![
    ⟨⟨powerIntervalFromScaled (788136024683/411159552000:ℚ) (41309309220540,41578980907843), powerIntervalFromScaled (3158660863283/1644638208000:ℚ) (41484238277170,41755861301188)⟩,⟨powerIntervalFromScaled (1978512767205856439/1000000000000000000:ℚ) (27018012837298,27056655538511), powerIntervalFromScaled (2032751492364748127/1000000000000000000:ℚ) (28103605851676,28145395563148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907)⟩,⟨powerIntervalFromScaled (1972211179345056439/1000000000000000000:ℚ) (26892757855970,26931041457963), powerIntervalFromScaled (2026896981436648127/1000000000000000000:ℚ) (27985783108248,28027228296788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (43981339074640,44281183593733), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44167745852104,44469723943452)⟩,⟨powerIntervalFromScaled (2245715752615856439/1000000000000000000:ℚ) (32493071067461,32548179713118), powerIntervalFromScaled (2304137756591148127/1000000000000000000:ℚ) (33731636280761,33790663227736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (3158660863283/1644638208000:ℚ) (41484238277170,41755861301188), powerIntervalFromScaled (1582388813917/822319104000:ℚ) (41659567517254,41933149775209)⟩,⟨powerIntervalFromScaled (1986865720592986627/1000000000000000000:ℚ) (27184323181943,27223443979326), powerIntervalFromScaled (2041346776613312609/1000000000000000000:ℚ) (28276867846065,28319165482394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783)⟩,⟨powerIntervalFromScaled (1981075833904686627/1000000000000000000:ℚ) (27069010400268,27107799548823), powerIntervalFromScaled (2036012038370712609/1000000000000000000:ℚ) (28169291974242,28211274066560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44167745852104,44469723943452), powerIntervalFromScaled (271425029413/137053184000:ℚ) (44354579442302,44658699653789)⟩,⟨powerIntervalFromScaled (2255216478086386627/1000000000000000000:ℚ) (32693499010854,32749237174776), powerIntervalFromScaled (2313901764471312609/1000000000000000000:ℚ) (33940048562151,33999741353499)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713)⟩ ![
    ⟨⟨powerIntervalFromScaled (1582388813917/822319104000:ℚ) (41659567517254,41933149775209), powerIntervalFromScaled (634178878477/328927641600:ℚ) (41835297080175,42110846479936)⟩,⟨powerIntervalFromScaled (1995214744910129703/1000000000000000000:ℚ) (27350874641009,27390475698205), powerIntervalFromScaled (2049938412947763867/1000000000000000000:ℚ) (28450389537099,28493197394138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720)⟩,⟨powerIntervalFromScaled (1989938997099029703/1000000000000000000:ℚ) (27245593694431,27284890997904), powerIntervalFromScaled (2045125934326163867/1000000000000000000:ℚ) (28353152918599,28395674673862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (44354579442302,44658699653789), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44541839994021,44848110884944)⟩,⟨powerIntervalFromScaled (2264715937414929703/1000000000000000000:ℚ) (32894286090236,32950656677634), powerIntervalFromScaled (2323664853448563867/1000000000000000000:ℚ) (34148843131985,34209204840326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (634178878477/328927641600:ℚ) (41835297080175,42110846479936), powerIntervalFromScaled (397126394617/205579776000:ℚ) (42011427105095,42288951565165)⟩,⟨powerIntervalFromScaled (500889955498154879/250000000000000000:ℚ) (27517665674218,27557749147832), powerIntervalFromScaled (2058526381917070821/1000000000000000000:ℚ) (28624169347455,28667489713920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506)⟩,⟨powerIntervalFromScaled (499700163016579879/250000000000000000:ℚ) (27422506346731,27462314408007), powerIntervalFromScaled (2054238651251170821/1000000000000000000:ℚ) (28537364522701,28580428694594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44541839994021,44848110884944), powerIntervalFromScaled (40871271271/20557977600:ℚ) (44729527655811,45037957796864)⟩,⟨powerIntervalFromScaled (568553528344304879/250000000000000000:ℚ) (33095430906177,33152436816512), powerIntervalFromScaled (2333427005086970821/1000000000000000000:ℚ) (34358018563101,34419052255297)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024)⟩ ![
    ⟨⟨powerIntervalFromScaled (397126394617/205579776000:ℚ) (42011427105095,42288951565165), powerIntervalFromScaled (187242818911/96743424000:ℚ) (42187957730954,42467465180458)⟩,⟨powerIntervalFromScaled (251487616719975693/125000000000000000:ℚ) (27684694747148,27725262786749), powerIntervalFromScaled (2067110664159571391/1000000000000000000:ℚ) (28798205705625,28842040863095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669)⟩,⟨powerIntervalFromScaled (250957597753250693/125000000000000000:ℚ) (27599746971230,27640068387723), powerIntervalFromScaled (2063350171180671391/1000000000000000000:ℚ) (28721925373682,28765534710409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (44729527655811,45037957796864), powerIntervalFromScaled (546000396007/274106368000:ℚ) (44917642575986,45228240549247)⟩,⟨powerIntervalFromScaled (285463873603925693/125000000000000000:ℚ) (33296932064617,33354576191596), powerIntervalFromScaled (2343188201038471391/1000000000000000000:ℚ) (34567573433669,34629282170823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (187242818911/96743424000:ℚ) (42187957730954,42467465180458), powerIntervalFromScaled (1594622343019/822319104000:ℚ) (42364889096474,42646387475142)⟩,⟨powerIntervalFromScaled (2020238062214163511/1000000000000000000:ℚ) (27851960331168,27893015079296), powerIntervalFromScaled (207569124040253419/100000000000000000:ℚ) (28972497045871,29016849268793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474)⟩,⟨powerIntervalFromScaled (2016519370278063511/1000000000000000000:ℚ) (27777314187721,27818151551375), powerIntervalFromScaled (207246047623573419/100000000000000000:ℚ) (28906834064371,28950991308656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (44917642575986,45228240549247), powerIntervalFromScaled (820575762601/411159552000:ℚ) (45106184902629,45418959301543)⟩,⟨powerIntervalFromScaled (2293206546717363511/1000000000000000000:ℚ) (33498788176816,33557073408395), powerIntervalFromScaled (235294842304263419/100000000000000000:ℚ) (34777506327154,34839893164613)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676)⟩ ![
    ⟨⟨powerIntervalFromScaled (1594622343019/822319104000:ℚ) (42364889096474,42646387475142), powerIntervalFromScaled (3195361450589/1644638208000:ℚ) (42542221340159,42825718598315)⟩,⟨powerIntervalFromScaled (507142797360452039/250000000000000000:ℚ) (28019460903421,28061004495587), powerIntervalFromScaled (2084268091461969141/1000000000000000000:ℚ) (29147041808187,29191913363878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922)⟩,⟨powerIntervalFromScaled (506344100050877039/250000000000000000:ℚ) (27955206621697,27996562518990), powerIntervalFromScaled (2081569548622669141/1000000000000000000:ℚ) (29092089193234,29136797082320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (45106184902629,45418959301543), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45295154783586,45610114212951)⟩,⟨powerIntervalFromScaled (575675192514327039/250000000000000000:ℚ) (33700997859331,33759927077719), powerIntervalFromScaled (2362707652925569141/1000000000000000000:ℚ) (34987815832261,35050883819613)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (3195361450589/1644638208000:ℚ) (42542221340159,42825718598315), powerIntervalFromScaled (160073910757/82231910400:ℚ) (42719954600294,43005458698840)⟩,⟨powerIntervalFromScaled (1018450148805400849/500000000000000000:ℚ) (28187194946744,28229229511436), powerIntervalFromScaled (83713647929645013/40000000000000000:ℚ) (29321838438228,29367231586877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755)⟩,⟨powerIntervalFromScaled (1017115927631000849/500000000000000000:ℚ) (28133422904259,28175299916200), powerIntervalFromScaled (83627094825305013/40000000000000000:ℚ) (29277689364327,29322950629976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45295154783586,45610114212951), powerIntervalFromScaled (137287683297/68526592000:ℚ) (45484552366473,45801705442426)⟩,⟨powerIntervalFromScaled (1156096820976750849/500000000000000000:ℚ) (33903559733938,33963135815594), powerIntervalFromScaled (94898634903989013/40000000000000000:ℚ) (35198500542898,35262252723973)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961)⟩ ![
    ⟨⟨powerIntervalFromScaled (160073910757/82231910400:ℚ) (42719954600294,43005458698840), powerIntervalFromScaled (3207594979691/1644638208000:ℚ) (42898089014949,43185607925351)⟩,⟨powerIntervalFromScaled (2045225368970489991/1000000000000000000:ℚ) (28355160949620,28397688608306), powerIntervalFromScaled (2101410541730188829/1000000000000000000:ℚ) (29496885387273,29542802381943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456)⟩,⟨powerIntervalFromScaled (2043085718992189991/1000000000000000000:ℚ) (28311961672083,28354362374217), powerIntervalFromScaled (2099783924640688829/1000000000000000000:ℚ) (29463633187234,29509450555728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (45484552366473,45801705442426), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45674377798673,45993733148675)⟩,⟨powerIntervalFromScaled (2321685145588389991/1000000000000000000:ℚ) (34106472427599,34166698243235), powerIntervalFromScaled (2382223064062588829/1000000000000000000:ℚ) (35409559058116,35473998470987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207594979691/1644638208000:ℚ) (42898089014949,43185607925351), powerIntervalFromScaled (1606855872121/822319104000:ℚ) (43076624721977,43366166426254)⟩,⟨powerIntervalFromScaled (410709277170357951/200000000000000000:ℚ) (28523357406150,28566380273282), powerIntervalFromScaled (2109976103005818901/1000000000000000000:ℚ) (29672181112177,29718624198811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247)⟩,⟨powerIntervalFromScaled (410387595002257951/200000000000000000:ℚ) (28490821567369,28533748529776), powerIntervalFromScaled (2108889193105118901/1000000000000000000:ℚ) (29649919277017,29696295469155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45674377798673,45993733148675), powerIntervalFromScaled (826876436963/411159552000:ℚ) (45864631227339,46186197490157)⟩,⟨powerIntervalFromScaled (466235052844837951/200000000000000000:ℚ) (34309734572421,34370612987002), powerIntervalFromScaled (2391979209396118901/1000000000000000000:ℚ) (35620989982069,35686119659050)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606855872121/822319104000:ℚ) (43076624721977,43366166426254), powerIntervalFromScaled (3219828508793/1644638208000:ℚ) (43255561859014,43547134349723)⟩,⟨powerIntervalFromScaled (2061863330665297041/1000000000000000000:ℚ) (28691782815975,28735302998993), powerIntervalFromScaled (2118537863229507491/1000000000000000000:ℚ) (29847724075309,29894695492726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094)⟩,⟨powerIntervalFromScaled (2060788607013497041/1000000000000000000:ℚ) (28670001237770,28713457025067), powerIntervalFromScaled (2117993158566607491/1000000000000000000:ℚ) (29836546254158,29883483985260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (45864631227339,46186197490157), powerIntervalFromScaled (32488298257/16123904000:ℚ) (46055312799392,46379098625091)⟩,⟨powerIntervalFromScaled (2340663981201497041/1000000000000000000:ℚ) (34513344805594,34574878678343), powerIntervalFromScaled (2401734290766307491/1000000000000000000:ℚ) (35832791923971,35898614891618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3219828508793/1644638208000:ℚ) (43255561859014,43547134349723), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1035088092950587231/500000000000000000:ℚ) (28860435684241,28904455283576), powerIntervalFromScaled (2127095803648079251/1000000000000000000:ℚ) (30023512744519,30071014724424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1034818799385137231/500000000000000000:ℚ) (28849499336359,28893486507700), powerIntervalFromScaled (2127095803648079251/1000000000000000000:ℚ) (30023512744519,30071014724424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (46055312799392,46379098625091), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46246422661527,46572436711448)⟩,⟨powerIntervalFromScaled (1175075639969487231/500000000000000000:ℚ) (34717301769354,34779493953749), powerIntervalFromScaled (2411488290422379251/1000000000000000000:ℚ) (36044963498049,36111482777160)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T1Pack4Fast.wy smallRowParametersB8T1Pack4Fast.wz smallRowParametersB8T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4489583273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4154095273129/8000000000000:ℚ)):ℝ)*|v|^p+(((315713/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(6484584173/6424368000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4741686273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4219782273129/8000000000000:ℚ)):ℝ)*|v|^p+(((136487/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
