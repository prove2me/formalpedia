-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_2_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:16:59.805854+00:00
-- url     : https://prove2.me/submissions/2d7168e5-f973-4172-8934-b1b5b1ba4fa8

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

def smallRowParametersB6T2Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5050602273129/8000000000000:ℚ),(4476666273129/8000000000000:ℚ),(2101/10000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (232871063/1606092000:ℚ) (151397562009,154349572377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (151397562009,154349572377), powerIntervalFromScaled (882523/3212184:ℚ) (605994372676,613874134889)⟩,⟨powerIntervalFromScaled (92102528965152221/200000000000000000:ℚ) (3216139472285,3221464413887), powerIntervalFromScaled (14117469450639139/20000000000000000:ℚ) (6007489221719,6011955218457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943), powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770)⟩,⟨powerIntervalFromScaled (84137077027532221/200000000000000000:ℚ) (2817498151157,2822707747351), powerIntervalFromScaled (13589362035093139/20000000000000000:ℚ) (5681585806869,5686272028348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316)⟩,⟨powerIntervalFromScaled (81328477076612221/200000000000000000:ℚ) (2680973814668,2686125534216), powerIntervalFromScaled (13473509396103139/20000000000000000:ℚ) (5610864455706,5615594920954)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (605994372676,613874134889), powerIntervalFromScaled (1090913437/3212184000:ℚ) (959948716132,970371724799)⟩,⟨powerIntervalFromScaled (62206016180854209/100000000000000000:ℚ) (4993262765109,4998322491215), powerIntervalFromScaled (743529977411459183/1000000000000000000:ℚ) (6482080904880,6486180468354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505)⟩,⟨powerIntervalFromScaled (57789283253794209/100000000000000000:ℚ) (4483234257305,4488482370596), powerIntervalFromScaled (703982373466959183/1000000000000000000:ℚ) (5983958014638,5988440792484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879)⟩,⟨powerIntervalFromScaled (55830145590054209/100000000000000000:ℚ) (4262637209339,4267941122116), powerIntervalFromScaled (690018883816959183/1000000000000000000:ℚ) (5811116422979,5815718293683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (959948716132,970371724799), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (330353523462628563/500000000000000000:ℚ) (5453555584220,5458379779752), powerIntervalFromScaled (156222075521155673/200000000000000000:ℚ) (6966942499292,6970615393180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (306924637079778563/500000000000000000:ℚ) (4897136223189,4902237511170), powerIntervalFromScaled (147434932420755673/200000000000000000:ℚ) (6401185298242,6405351007422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648)⟩,⟨powerIntervalFromScaled (293853975697378563/500000000000000000:ℚ) (4595067775224,4600281504906), powerIntervalFromScaled (143532831507435673/200000000000000000:ℚ) (6154859376483,6159217243300)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (561399637/1284873600:ℚ) (1658415835225,1672204233935)⟩,⟨powerIntervalFromScaled (708141871047688151/1000000000000000000:ℚ) (6035753739930,6040199402518), powerIntervalFromScaled (384786393214595103/500000000000000000:ℚ) (6816909473373,6820719812423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764)⟩,⟨powerIntervalFromScaled (660588319064788151/1000000000000000000:ℚ) (5452121948834,5456946968453), powerIntervalFromScaled (361444938993795103/500000000000000000:ℚ) (6220535398704,6224843413209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712)⟩,⟨powerIntervalFromScaled (630789567669988151/1000000000000000000:ℚ) (5096105829422,5101118103995), powerIntervalFromScaled (348410839546945103/500000000000000000:ℚ) (5895121897038,5899666807740)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1658415835225,1672204233935), powerIntervalFromScaled (5822386807/12848736000:ℚ) (1794908056192,1809171761176)⟩,⟨powerIntervalFromScaled (181819675316250783/250000000000000000:ℚ) (6275863568510,6280128800769), powerIntervalFromScaled (37973065504436559/50000000000000000:ℚ) (6686274429586,6690200528464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2270949017934,2286515610837)⟩,⟨powerIntervalFromScaled (169886079074725783/250000000000000000:ℚ) (5682518165426,5687203795012), powerIntervalFromScaled (35602646191411559/50000000000000000:ℚ) (6084584397875,6088994476605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2587587160447,2603757539839)⟩,⟨powerIntervalFromScaled (161955030849675783/250000000000000000:ℚ) (5298644967083,5303555000987), powerIntervalFromScaled (34115975337291559/50000000000000000:ℚ) (5716500971512,5721164875769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (5822386807/12848736000:ℚ) (1794908056192,1809171761176), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1937237882381,1951946113856)⟩,⟨powerIntervalFromScaled (145699970806230467/200000000000000000:ℚ) (6291285709499,6295538889718), powerIntervalFromScaled (95081416759884323/125000000000000000:ℚ) (6701607355752,6705520058881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2270949017934,2286515610837), powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178)⟩,⟨powerIntervalFromScaled (136139528359790467/200000000000000000:ℚ) (5696633098093,5701309739812), powerIntervalFromScaled (89130904738109323/125000000000000000:ℚ) (6097018541774,6101419468094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2587587160447,2603757539839), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056)⟩,⟨powerIntervalFromScaled (129396623942230467/200000000000000000:ℚ) (5288632498870,5293547855764), powerIntervalFromScaled (85172927956696823/125000000000000000:ℚ) (5705031266437,5709702536321)⟩⟩]))

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1937237882381,1951946113856), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2085440322432,2100560061850)⟩,⟨powerIntervalFromScaled (728529289355009201/1000000000000000000:ℚ) (6291657600912,6295910489826), powerIntervalFromScaled (760650253007108349/1000000000000000000:ℚ) (6701593421581,6705506136906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503)⟩,⟨powerIntervalFromScaled (680773419589709201/1000000000000000000:ℚ) (5697560889755,5702236938904), powerIntervalFromScaled (712963541554808349/1000000000000000000:ℚ) (6095971588585,6100373286963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2919208214894,2935819080718)⟩,⟨powerIntervalFromScaled (645003387468209201/1000000000000000000:ℚ) (5264974264491,5269902089093), powerIntervalFromScaled (679303705247808349/1000000000000000000:ℚ) (5679574853090,5684262350434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2085440322432,2100560061850), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2239549394559,2255045436935)⟩,⟨powerIntervalFromScaled (727367227407108079/1000000000000000000:ℚ) (6276981177099,6281245537828), powerIntervalFromScaled (759458310015864319/1000000000000000000:ℚ) (6686235789037,6690161921609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010)⟩,⟨powerIntervalFromScaled (679772988799608079/1000000000000000000:ℚ) (5685315884780,5689999736937), powerIntervalFromScaled (711803319088264319/1000000000000000000:ℚ) (6081464290348,6085876659890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2919208214894,2935819080718), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017)⟩,⟨powerIntervalFromScaled (641881979398908079/1000000000000000000:ℚ) (5227741015472,5232688147614), powerIntervalFromScaled (676081520769664319/1000000000000000000:ℚ) (5640205520441,5644917786469)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2239549394559,2255045436935), powerIntervalFromScaled (1331189711/2569747200:ℚ) (2399598186311,2415433189690)⟩,⟨powerIntervalFromScaled (362507040099099379/500000000000000000:ℚ) (6247295020056,6251582431960), powerIntervalFromScaled (15141519285207881/20000000000000000:ℚ) (6655573807028,6659526573678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359)⟩,⟨powerIntervalFromScaled (338848919315649379/500000000000000000:ℚ) (5659943202070,5664643100290), powerIntervalFromScaled (14191364466173881/20000000000000000:ℚ) (6053547746062,6057980508233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017), powerIntervalFromScaled (40954383353/68526592000:ℚ) (3272483974897,3289372944296)⟩,⟨powerIntervalFromScaled (318810052368799379/500000000000000000:ℚ) (5177039133054,5182011934894), powerIntervalFromScaled (13434364302743881/20000000000000000:ℚ) (5587032077342,5591777160436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1331189711/2569747200:ℚ) (2399598186311,2415433189690), powerIntervalFromScaled (429021187/803046000:ℚ) (2565618908931,2581753441240)⟩,⟨powerIntervalFromScaled (721470453592291451/1000000000000000000:ℚ) (6202674483558,6206996156124), powerIntervalFromScaled (150700778661291719/200000000000000000:ℚ) (6609683130280,6613675374348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359), powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888)⟩,⟨powerIntervalFromScaled (674549613327491451/1000000000000000000:ℚ) (5621518770278,5626242652828), powerIntervalFromScaled (141252016273291719/200000000000000000:ℚ) (6012303445757,6016765992699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/68526592000:ℚ) (3272483974897,3289372944296), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343)⟩,⟨powerIntervalFromScaled (632219133881991451/1000000000000000000:ℚ) (5113010987087,5118015170504), powerIntervalFromScaled (133243062889571719/200000000000000000:ℚ) (5520198690241,5524983973927)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2565618908931,2581753441240), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2915700903621,2932308057127)⟩,⟨powerIntervalFromScaled (698909897906082913/1000000000000000000:ℚ) (5920985050389,5925512072160), powerIntervalFromScaled (759996806956779593/1000000000000000000:ℚ) (6693172691505,6697092769987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408)⟩,⟨powerIntervalFromScaled (653136048177982913/1000000000000000000:ℚ) (5362375199387,5367250707783), powerIntervalFromScaled (713134711684479593/1000000000000000000:ℚ) (6098112807432,6102512926525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3843423944257,3860397556268)⟩,⟨powerIntervalFromScaled (606100947991982913/1000000000000000000:ℚ) (4806969152608,4812106926624), powerIntervalFromScaled (670828342578679593/1000000000000000000:ℚ) (5576207225707,5580958899446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2915700903621,2932308057127), powerIntervalFromScaled (384895037/642436800:ℚ) (3290037325690,3306935361054)⟩,⟨powerIntervalFromScaled (342336048936840517/500000000000000000:ℚ) (5745359125950,5750004349849), powerIntervalFromScaled (93218998962839613/125000000000000000:ℚ) (6510440257539,6514516283296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766)⟩,⟨powerIntervalFromScaled (320263228251240517/500000000000000000:ℚ) (5211597926627,5216553309911), powerIntervalFromScaled (87501367360452113/125000000000000000:ℚ) (5934636157920,5939153671115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3843423944257,3860397556268), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744)⟩,⟨powerIntervalFromScaled (294259753102340517/500000000000000000:ℚ) (4604353596220,4609564291187), powerIntervalFromScaled (81622460954889613/125000000000000000:ℚ) (5360497223703,5365373765333)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3290037325690,3306935361054), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (311669404134121109/500000000000000000:ℚ) (5008285270234,5013338256060), powerIntervalFromScaled (743003661995230903/1000000000000000000:ℚ) (6475369333553,6479474441075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766), powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988)⟩,⟨powerIntervalFromScaled (291960709999421109/500000000000000000:ℚ) (4551820743483,4557048245518), powerIntervalFromScaled (698867197726830903/1000000000000000000:ℚ) (5920455838416,5924983227883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218)⟩,⟨powerIntervalFromScaled (260580583987921109/500000000000000000:ℚ) (3854256289548,3859618873106), powerIntervalFromScaled (646840305933730903/1000000000000000000:ℚ) (5286924719806,5291840981861)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (358225694804362769/500000000000000000:ℚ) (6139649070783,6144018337951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (338502443135612769/500000000000000000:ℚ) (5651478535469,5656183750031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (307082958122462769/500000000000000000:ℚ) (4900832242706,4905931983156)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2140887392251/5000000000000:ℚ) (2891207705029,2896444505841)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592), powerIntervalFromScaled (527096249/401523000:ℚ) (17999801504668,18048848970951)⟩,⟨powerIntervalFromScaled (174370378841882913/1000000000000000000:ℚ) (776788289915,779688206345), powerIntervalFromScaled (621512291659330903/1000000000000000000:ℚ) (4986830344457,4991892936522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225)⟩,⟨powerIntervalFromScaled (100280874387882913/1000000000000000000:ℚ) (345795303018,347496120941), powerIntervalFromScaled (495845572286730903/1000000000000000000:ℚ) (3583464648659,3588831710651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974)⟩,⟨powerIntervalFromScaled (289462075319582913/1000000000000000000:ℚ) (1630529108959,1634847450572), powerIntervalFromScaled (729978756461630903/1000000000000000000:ℚ) (6309979043093,6314217541069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17999801504668,18048848970951), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (419962444907988151/1000000000000000000:ℚ) (2810417566971,2815624402926), powerIntervalFromScaled (190517410075911719/200000000000000000:ℚ) (9314044711704,9315009982755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (295194261801188151/1000000000000000000:ℚ) (1677982779737,1682356414535), powerIntervalFromScaled (153254431286631719/200000000000000000:ℚ) (6774179139781,6778027748384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847)⟩,⟨powerIntervalFromScaled (527621048433588151/1000000000000000000:ℚ) (3924348204585,3929705027354), powerIntervalFromScaled (209812444404451719/200000000000000000:ℚ) (10724747506528,10725843482063)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24263489983829,24363263348420)⟩,⟨powerIntervalFromScaled (376643625245328563/500000000000000000:ℚ) (6606903136297,6610897756971), powerIntervalFromScaled (211610316812195673/200000000000000000:ℚ) (10859262144129,10860569566797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426)⟩,⟨powerIntervalFromScaled (284236146769578563/500000000000000000:ℚ) (4376720313514,4381997394544), powerIntervalFromScaled (167555226712315673/200000000000000000:ℚ) (7718609823056,7721525178868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348)⟩,⟨powerIntervalFromScaled (424478591504628563/500000000000000000:ℚ) (7869779071841,7872528845920), powerIntervalFromScaled (229351967210755673/200000000000000000:ℚ) (12214597031813,12218166148896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24263489983829,24363263348420), powerIntervalFromScaled (252516587/160609200:ℚ) (26575540285075,26696067852642)⟩,⟨powerIntervalFromScaled (89006633267134209/100000000000000000:ℚ) (8433479745506,8435575408316), powerIntervalFromScaled (1218356199943259183/1000000000000000000:ℚ) (13344478139472,13350102230866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272)⟩,⟨powerIntervalFromScaled (67165696617394209/100000000000000000:ℚ) (5586286801669,5591032339499), powerIntervalFromScaled (961664700006259183/1000000000000000000:ℚ) (9444180192581,9444967833499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576)⟩,⟨powerIntervalFromScaled (97799689432414209/100000000000000000:ℚ) (9679748749428,9680208230049), powerIntervalFromScaled (1298097181736659183/1000000000000000000:ℚ) (14639374125807,14647524979968)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26575540285075,26696067852642), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27774032910288,27905694136237)⟩,⟨powerIntervalFromScaled (537930132646034777/500000000000000000:ℚ) (11127302856713,11129038857737), powerIntervalFromScaled (25124052847131139/20000000000000000:ℚ) (13954341114213,13961133373144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592)⟩,⟨powerIntervalFromScaled (410723493589384777/500000000000000000:ℚ) (7499512482769,7502660146000), powerIntervalFromScaled (19607506973841139/20000000000000000:ℚ) (9714207464364,9714618237208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297)⟩,⟨powerIntervalFromScaled (577435018256834777/500000000000000000:ℚ) (12340996143808,12344787802015), powerIntervalFromScaled (26620110669251139/20000000000000000:ℚ) (15184678577110,15193944559070)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27774032910288,27905694136237), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29000961413822,29144270801080)⟩,⟨powerIntervalFromScaled (1147719013240282113/1000000000000000000:ℚ) (12229524588106,12233119887710), powerIntervalFromScaled (667320810019573427/500000000000000000:ℚ) (15245314869009,15254706639713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261)⟩,⟨powerIntervalFromScaled (874393787429882113/1000000000000000000:ℚ) (8217119305276,8219472727859), powerIntervalFromScaled (519528210778623427/500000000000000000:ℚ) (10575646674684,10576511159802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739)⟩,⟨powerIntervalFromScaled (1221821354517182113/1000000000000000000:ℚ) (13399957803767,13405686505314), powerIntervalFromScaled (702100611652523427/500000000000000000:ℚ) (16419848219711,16431744537627)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29000961413822,29144270801080), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30256416999395,30411896514260)⟩,⟨powerIntervalFromScaled (609911327665362461/500000000000000000:ℚ) (13367948302325,13373616606977), powerIntervalFromScaled (1413382793831437637/1000000000000000000:ℚ) (16576924042715,16589164827294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609)⟩,⟨powerIntervalFromScaled (463487748879212461/500000000000000000:ℚ) (8949980240685,8951428259341), powerIntervalFromScaled (1097414947166337637/1000000000000000000:ℚ) (11454468947667,11456740843161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193)⟩,⟨powerIntervalFromScaled (644358741644512461/500000000000000000:ℚ) (14485104971608,14492945698108), powerIntervalFromScaled (1477392288524737637/1000000000000000000:ℚ) (17684977199809,17699708685224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30256416999395,30411896514260), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31540489365014,31708668333172)⟩,⟨powerIntervalFromScaled (258432351650832221/200000000000000000:ℚ) (14541693513587,14549647722301), powerIntervalFromScaled (11939321587040221/8000000000000000:ℚ) (17948292909877,17963631471158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309)⟩,⟨powerIntervalFromScaled (195836050988252221/200000000000000000:ℚ) (9696888269221,9697323545229), powerIntervalFromScaled (9243499027949821/8000000000000000:ℚ) (12349853634481,12353660958627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410)⟩,⟨powerIntervalFromScaled (271109497574372221/200000000000000000:ℚ) (15595421016724,15605545934600), powerIntervalFromScaled (12404529403230621/8000000000000000:ℚ) (18979023213189,18996791770134)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31540489365014,31708668333172), powerIntervalFromScaled (22076840893/12848736000:ℚ) (32193284472451,32368013936602)⟩,⟨powerIntervalFromScaled (1392978684750396977/1000000000000000000:ℚ) (16228498081537,16239977742972), powerIntervalFromScaled (301012339329579511/200000000000000000:ℚ) (18170905206835,18186761416729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353)⟩,⟨powerIntervalFromScaled (1059248039088096977/1000000000000000000:ℚ) (10877205451744,10878541264881), powerIntervalFromScaled (231468569964599511/200000000000000000:ℚ) (12379617017255,12383477050917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257)⟩,⟨powerIntervalFromScaled (1450552262310296977/1000000000000000000:ℚ) (17217604465206,17231272608956), powerIntervalFromScaled (312033454862679511/200000000000000000:ℚ) (19150941674068,19169123634691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (32193284472451,32368013936602), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32853266756377,33034681762309)⟩,⟨powerIntervalFromScaled (357501728733701307/250000000000000000:ℚ) (16862522133284,16875394800603), powerIntervalFromScaled (772043595358517951/500000000000000000:ℚ) (18863286435465,18880777968754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828)⟩,⟨powerIntervalFromScaled (271417604313551307/250000000000000000:ℚ) (11275834614534,11277812189331), powerIntervalFromScaled (592734769734467951/500000000000000000:ℚ) (12821571972072,12826226871647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133)⟩,⟨powerIntervalFromScaled (371140080252576307/250000000000000000:ℚ) (17810462538443,17825482620422), powerIntervalFromScaled (798034843149717951/500000000000000000:ℚ) (19798128102450,19817886417376)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32853266756377,33034681762309), powerIntervalFromScaled (22493621767/12848736000:ℚ) (33520447028872,33708683514530)⟩,⟨powerIntervalFromScaled (29341815043041443/20000000000000000:ℚ) (17505126962864,17519447096016), powerIntervalFromScaled (79158905446461549/50000000000000000:ℚ) (19564960782656,19584147547973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345)⟩,⟨powerIntervalFromScaled (22239876605491443/20000000000000000:ℚ) (11677441840290,11680086820463), powerIntervalFromScaled (60675178320536549/50000000000000000:ℚ) (13266906082553,13272384473456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230)⟩,⟨powerIntervalFromScaled (30370953735203443/20000000000000000:ℚ) (18409246293336,18425661150788), powerIntervalFromScaled (81597982519961549/50000000000000000:ℚ) (20451830723735,20473212709417)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (33520447028872,33708683514530), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34194836017417,34390030807010)⟩,⟨powerIntervalFromScaled (1504229173149401519/1000000000000000000:ℚ) (18156223960455,18172045908003), powerIntervalFromScaled (811166657236893731/500000000000000000:ℚ) (20275839090888,20296780896762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053)⟩,⟨powerIntervalFromScaled (1138216969534201519/1000000000000000000:ℚ) (12081899540199,12085237086513), powerIntervalFromScaled (620721743639043731/500000000000000000:ℚ) (13715488025129,13721818028030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559)⟩,⟨powerIntervalFromScaled (1552513161364401519/1000000000000000000:ℚ) (19013846639873,19031698751498), powerIntervalFromScaled (833917921214343731/500000000000000000:ℚ) (21111937749255,21134990357764)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34194836017417,34390030807010), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34876444366332,35078735164529)⟩,⟨powerIntervalFromScaled (1541421180598943977/1000000000000000000:ℚ) (18815727295062,18833105293392), powerIntervalFromScaled (51923490608950571/31250000000000000:ℚ) (20995834889297,21018591443042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623)⟩,⟨powerIntervalFromScaled (1164338554960043977/1000000000000000000:ℚ) (12489083206128,12493137997810), powerIntervalFromScaled (39665246574869321/31250000000000000:ℚ) (14167189465387,14174398697305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089)⟩,⟨powerIntervalFromScaled (1586455574358543977/1000000000000000000:ℚ) (19624156990398,19643488476563), powerIntervalFromScaled (53240530282575571/31250000000000000:ℚ) (21778339840733,21803109659565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34876444366332,35078735164529), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35565282638173,35774808024389)⟩,⟨powerIntervalFromScaled (789332901017146059/500000000000000000:ℚ) (19483553751935,19502541924560), powerIntervalFromScaled (10630201149068243/6250000000000000:ℚ) (21724864241181,21749495147882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216)⟩,⟨powerIntervalFromScaled (595178666953446059/500000000000000000:ℚ) (12898871247697,12903667483973), powerIntervalFromScaled (4053235607917559/3125000000000000:ℚ) (14621884905558,14630000481062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839)⟩,⟨powerIntervalFromScaled (810186890954296059/500000000000000000:ℚ) (20240073133616,20260925756622), powerIntervalFromScaled (10872136040599493/6250000000000000:ℚ) (22450929990174,22477463242134)⟩⟩])

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35565282638173,35774808024389), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36261361315095,36478260737868)⟩,⟨powerIntervalFromScaled (80798104442380249/50000000000000000:ℚ) (20159622583198,20180274940146), powerIntervalFromScaled (870086857034913263/500000000000000000:ℚ) (22462845603552,22489410365143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428)⟩,⟨powerIntervalFromScaled (60813604005300249/50000000000000000:ℚ) (13311144842607,13316706244333), powerIntervalFromScaled (662342323862913263/500000000000000000:ℚ) (15079451543985,15088500076511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960)⟩,⟨powerIntervalFromScaled (82713333288565249/50000000000000000:ℚ) (20861493117837,20883908282266), powerIntervalFromScaled (887684499739513263/500000000000000000:ℚ) (23129603408380,23157945951542)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36261361315095,36478260737868), powerIntervalFromScaled (46862757467/25697472000:ℚ) (36612119059480,36832758063814)⟩,⟨powerIntervalFromScaled (417380955183254751/250000000000000000:ℚ) (21143158434344,21166290813286), powerIntervalFromScaled (871970305708483191/500000000000000000:ℚ) (22533913253898,22560666138737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642)⟩,⟨powerIntervalFromScaled (314574074515054751/250000000000000000:ℚ) (13988328763024,13995187287376), powerIntervalFromScaled (661272788849883191/500000000000000000:ℚ) (15043893659953,15052868955410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719)⟩,⟨powerIntervalFromScaled (426086959425704751/250000000000000000:ℚ) (21790495080604,21815296501611), powerIntervalFromScaled (888674606503733191/500000000000000000:ℚ) (23167300051901,23195743954283)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (46862757467/25697472000:ℚ) (36612119059480,36832758063814), powerIntervalFromScaled (367743343/200761500:ℚ) (36964690800186,37189104571631)⟩,⟨powerIntervalFromScaled (168838488978013411/100000000000000000:ℚ) (21492998723446,21517029555039), powerIntervalFromScaled (1763478519982492647/1000000000000000000:ℚ) (22903656230308,22931393134663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642), powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210)⟩,⟨powerIntervalFromScaled (127133003481433411/100000000000000000:ℚ) (14200499145900,14207774057222), powerIntervalFromScaled (1336137583940392647/1000000000000000000:ℚ) (15270284061822,15279727733280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778)⟩,⟨powerIntervalFromScaled (172143964087143411/100000000000000000:ℚ) (22110455925830,22136092760555), powerIntervalFromScaled (1795080717797192647/1000000000000000000:ℚ) (23505710037289,23535067866086)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36964690800186,37189104571631), powerIntervalFromScaled (47279538341/25697472000:ℚ) (37319077825456,37547301656657)⟩,⟨powerIntervalFromScaled (68290341872115913/40000000000000000:ℚ) (21844879939601,21869822876270), powerIntervalFromScaled (89151545979713587/50000000000000000:ℚ) (23275568167171,23304303681200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610)⟩,⟨powerIntervalFromScaled (51373490564555913/40000000000000000:ℚ) (14413239739102,14420936814104), powerIntervalFromScaled (67485205484478587/50000000000000000:ℚ) (15497310858367,15507229155295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156)⟩,⟨powerIntervalFromScaled (69540987221587913/40000000000000000:ℚ) (22431756633885,22458239203289), powerIntervalFromScaled (90640348572208587/50000000000000000:ℚ) (23845563090035,23875845922970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (37319077825456,37547301656657), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37675281418752,37907350709112)⟩,⟨powerIntervalFromScaled (215768085045377939/125000000000000000:ℚ) (22198792791364,22224661471030), powerIntervalFromScaled (1802597689014503023/1000000000000000000:ℚ) (23649639707325,23679388408113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766)⟩,⟨powerIntervalFromScaled (162164730099490439/125000000000000000:ℚ) (14626536573268,14634661528970), powerIntervalFromScaled (1363244997279903023/1000000000000000000:ℚ) (15724959680299,15735358790639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821)⟩,⟨powerIntervalFromScaled (219450353092402939/125000000000000000:ℚ) (22754385182834,22781723762986), powerIntervalFromScaled (1830527830585403023/1000000000000000000:ℚ) (24186846921306,24218065790870)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37675281418752,37907350709112), powerIntervalFromScaled (9539263843/5139494400:ℚ) (38033302858792,38269253114140)⟩,⟨powerIntervalFromScaled (218130397540424227/125000000000000000:ℚ) (22554728111777,22581536157834), powerIntervalFromScaled (1822178708419256849/1000000000000000000:ℚ) (24025861616309,24056638067831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073)⟩,⟨powerIntervalFromScaled (163783952643061727/125000000000000000:ℚ) (14840375822195,14848934316048), powerIntervalFromScaled (1376760090612556849/1000000000000000000:ℚ) (15953216299935,15964102350202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722)⟩,⟨powerIntervalFromScaled (221584242862799227/125000000000000000:ℚ) (23078329668553,23106534490664), powerIntervalFromScaled (1848243153377456849/1000000000000000000:ℚ) (24529549359017,24561715252480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (38033302858792,38269253114140), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38393143419590,38633010251851)⟩,⟨powerIntervalFromScaled (352790787564691129/200000000000000000:ℚ) (22912676855153,22940437876447), powerIntervalFromScaled (1841773859372339701/1000000000000000000:ℚ) (24404224779249,24436043532324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428)⟩,⟨powerIntervalFromScaled (264639692572971129/200000000000000000:ℚ) (15054743799612,15063741429617), powerIntervalFromScaled (1390249235130039701/1000000000000000000:ℚ) (16182066628073,16193445683460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819)⟩,⟨powerIntervalFromScaled (357947581167491129/200000000000000000:ℚ) (23403578302137,23432659552593), powerIntervalFromScaled (1865952799469139701/1000000000000000000:ℚ) (24873658345286,24906782204711)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38393143419590,38633010251851), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38754804370491,38998623497356)⟩,⟨powerIntervalFromScaled (1782876845255140689/1000000000000000000:ℚ) (23272630093973,23301357684782), powerIntervalFromScaled (1861383024797557179/1000000000000000000:ℚ) (24784720197806,24817595790065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253)⟩,⟨powerIntervalFromScaled (1336098225057940689/1000000000000000000:ℚ) (15269626956061,15279069260898), powerIntervalFromScaled (1403712277787257179/1000000000000000000:ℚ) (16411496710941,16423374775422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114)⟩,⟨powerIntervalFromScaled (1806794585702540689/1000000000000000000:ℚ) (23730119407350,23760087227749), powerIntervalFromScaled (1883656629973357179/1000000000000000000:ℚ) (25219161933938,25253254656195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38754804370491,38998623497356), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39118286976211,39366094220812)⟩,⟨powerIntervalFromScaled (1801811796239188091/1000000000000000000:ℚ) (23634579015895,23664286755910), powerIntervalFromScaled (940503044477285337/500000000000000000:ℚ) (25167338987296,25201285943141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520)⟩,⟨powerIntervalFromScaled (1348970768195788091/1000000000000000000:ℚ) (15485011875898,15494904335051), powerIntervalFromScaled (708574533512685337/500000000000000000:ℚ) (16641492727286,16653875743728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681)⟩,⟨powerIntervalFromScaled (1823843855981888091/1000000000000000000:ℚ) (24057941418194,24088805905381), powerIntervalFromScaled (950677253720735337/500000000000000000:ℚ) (25566048288130,25601120724914)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39118286976211,39366094220812), powerIntervalFromScaled (48529880963/25697472000:ℚ) (39483592496874,39735423787459)⟩,⟨powerIntervalFromScaled (1820758685602530963/1000000000000000000:ℚ) (23998514920877,24029216375184), powerIntervalFromScaled (475160734353319357/250000000000000000:ℚ) (25552072373867,25587105204440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781)⟩,⟨powerIntervalFromScaled (1361815954096930963/1000000000000000000:ℚ) (15700885274392,15711233308273), powerIntervalFromScaled (357639863186369357/250000000000000000:ℚ) (16872040985554,16884934835823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690)⟩,⟨powerIntervalFromScaled (1840885591461630963/1000000000000000000:ℚ) (24387032876536,24418804082641), powerIntervalFromScaled (479761573959094357/250000000000000000:ℚ) (25914305678013,25950368635862)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (39483592496874,39735423787459), powerIntervalFromScaled (243691357/128487360:ℚ) (39850722188047,40106613557658)⟩,⟨powerIntervalFromScaled (919858704678142527/500000000000000000:ℚ) (24364429218399,24396137937467), powerIntervalFromScaled (24003668212873367/12500000000000000:ℚ) (25938911691792,25975044894939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190)⟩,⟨powerIntervalFromScaled (687316822951742527/500000000000000000:ℚ) (15917233994933,15928042965016), powerIntervalFromScaled (18049291078538367/12500000000000000:ℚ) (17103127921164,17116538426237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446)⟩,⟨powerIntervalFromScaled (928959834103592527/500000000000000000:ℚ) (24717382429829,24750070362309), powerIntervalFromScaled (24209148256358367/12500000000000000:ℚ) (26263922478515,26300986718828)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39850722188047,40106613557658), powerIntervalFromScaled (48946661837/25697472000:ℚ) (40219677300774,40479664886930)⟩,⟨powerIntervalFromScaled (929343932336768709/500000000000000000:ℚ) (24732313424775,24765042944435), powerIntervalFromScaled (484989383980747973/250000000000000000:ℚ) (26327848380853,26365096441095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527)⟩,⟨powerIntervalFromScaled (693711854028968709/500000000000000000:ℚ) (16134045006338,16145320215286), powerIntervalFromScaled (364325105095672973/250000000000000000:ℚ) (17334740093873,17348673013954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407)⟩,⟨powerIntervalFromScaled (937472981769918709/500000000000000000:ℚ) (25048978828883,25082593450556), powerIntervalFromScaled (488602767042672973/250000000000000000:ℚ) (26614887167143,26652963406199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (40219677300774,40479664886930), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40590459081617,40854579125996)⟩,⟨powerIntervalFromScaled (187766994986838831/100000000000000000:ℚ) (25102159160563,25135923002001), powerIntervalFromScaled (979817531725621617/500000000000000000:ℚ) (26718873983824,26757251372324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527), powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228)⟩,⟨powerIntervalFromScaled (140018600628068831/100000000000000000:ℚ) (16351305400238,16363052092036), powerIntervalFromScaled (735315354587221617/500000000000000000:ℚ) (17566864185250,17581325219880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220)⟩,⟨powerIntervalFromScaled (189196435601548831/100000000000000000:ℚ) (25381810925732,25416362154821), powerIntervalFromScaled (986041893436821617/500000000000000000:ℚ) (26967188321895,27006287230878)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40590459081617,40854579125996), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40963068772685,41231357620811)⟩,⟨powerIntervalFromScaled (948331782187846541/500000000000000000:ℚ) (25473958148075,25508769817814), powerIntervalFromScaled (395865186038104949/200000000000000000:ℚ) (27111980144026,27151501318560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405)⟩,⟨powerIntervalFromScaled (706460203774096541/500000000000000000:ℚ) (16569002388562,16581225748649), powerIntervalFromScaled (296786801629984949/200000000000000000:ℚ) (17799486996215,17814481784392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746)⟩,⟨powerIntervalFromScaled (954487362701396541/500000000000000000:ℚ) (25715867671546,25751365381722), powerIntervalFromScaled (397949977196804949/200000000000000000:ℚ) (27320814619222,27360946824239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40963068772685,41231357620811), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41337507611674,41610001712600)⟩,⟨powerIntervalFromScaled (1915668608730506231/1000000000000000000:ℚ) (25847702208954,25883575198845), powerIntervalFromScaled (79961201116459141/40000000000000000:ℚ) (27507158602956,27547838007886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870)⟩,⟨powerIntervalFromScaled (1425626780072306231/1000000000000000000:ℚ) (16787123301117,16799828456522), powerIntervalFromScaled (59888406965539141/40000000000000000:ℚ) (18032595444651,18048129564944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085)⟩,⟨powerIntervalFromScaled (1925976952662206231/1000000000000000000:ℚ) (26051138114625,26087592135047), powerIntervalFromScaled (80296369446399141/40000000000000000:ℚ) (27675754832030,27716930914140)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41337507611674,41610001712600), powerIntervalFromScaled (9956044717/5139494400:ℚ) (41713776831898,41990512737901)⟩,⟨powerIntervalFromScaled (386936996909770197/200000000000000000:ℚ) (26223383261843,26260331049055), powerIntervalFromScaled (1009373624779883809/500000000000000000:ℚ) (27904401198037,27946253264284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164)⟩,⟨powerIntervalFromScaled (287660998655710197/200000000000000000:ℚ) (17005655583217,17018847602694), powerIntervalFromScaled (755229532643033809/500000000000000000:ℚ) (18266176563135,18282255533807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610)⟩,⟨powerIntervalFromScaled (388594183985110197/200000000000000000:ℚ) (26387611398439,26425031513796), powerIntervalFromScaled (1012530854665333809/500000000000000000:ℚ) (28031997827797,28074228323031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (41713776831898,41990512737901), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42091877662322,42372892028593)⟩,⟨powerIntervalFromScaled (61053518578386821/31250000000000000:ℚ) (26600993320129,26639029367136), powerIntervalFromScaled (509619372308403939/250000000000000000:ℚ) (28303699860388,28346739005405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575)⟩,⟨powerIntervalFromScaled (22671170590413723/15625000000000000:ℚ) (17224586793421,17238270687586), powerIntervalFromScaled (380920135257953939/250000000000000000:ℚ) (18500217496693,18516846775819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988)⟩,⟨powerIntervalFromScaled (15312160238092799/7812500000000000:ℚ) (26725276759736,26763672710294), powerIntervalFromScaled (510676794668278939/250000000000000000:ℚ) (28389532566685,28432827966074)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42091877662322,42372892028593), powerIntervalFromScaled (50197004459/25697472000:ℚ) (42471811327598,42757140911938)⟩,⟨powerIntervalFromScaled (1972751342330127841/1000000000000000000:ℚ) (26980524489769,27019662244344), powerIntervalFromScaled (2058220642165002483/1000000000000000000:ℚ) (28705046612711,28749287240460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575), powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164)⟩,⟨powerIntervalFromScaled (1463576425390127841/1000000000000000000:ℚ) (17443904601339,17458085322806), powerIntervalFromScaled (1536874462087602483/1000000000000000000:ℚ) (18734705500667,18751890486254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208)⟩,⟨powerIntervalFromScaled (1976933608729027841/1000000000000000000:ℚ) (27064123526724,27103505008370), powerIntervalFromScaled (2060345518592002483/1000000000000000000:ℚ) (28748348099756,28792718849358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (42471811327598,42757140911938), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (995900566379787231/500000000000000000:ℚ) (27361968967163,27402221862371), powerIntervalFromScaled (2077976604698856127/1000000000000000000:ℚ) (29108433567217,29153890068145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (738084694518887231/500000000000000000:ℚ) (17663596785485,17678279229005), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (996951050106387231/500000000000000000:ℚ) (27404141117257,27444517781542), powerIntervalFromScaled (2077976604698856127/1000000000000000000:ℚ) (29108433567217,29153890068145)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T2Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T2Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (739617643/2141456000:ℚ) (995650444459,1006291746999)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (995650444459,1006291746999), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1861475805109,1875953668806)⟩,⟨powerIntervalFromScaled (66860938286812221/200000000000000000:ℚ) (2012973510220,2017684638408), powerIntervalFromScaled (12428963685739139/20000000000000000:ℚ) (4986077845661,4991140772211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943), powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770)⟩,⟨powerIntervalFromScaled (84137077027532221/200000000000000000:ℚ) (2817498151157,2822707747351), powerIntervalFromScaled (13589362035093139/20000000000000000:ℚ) (5681585806869,5686272028348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316)⟩,⟨powerIntervalFromScaled (81328477076612221/200000000000000000:ℚ) (2680973814668,2686125534216), powerIntervalFromScaled (13473509396103139/20000000000000000:ℚ) (5610864455706,5615594920954)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1861475805109,1875953668806), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2404747175767,2420592247312)⟩,⟨powerIntervalFromScaled (47703810955724209/100000000000000000:ℚ) (3386375041305,3391726713176), powerIntervalFromScaled (617981834168159183/1000000000000000000:ℚ) (4945443037233,4950523779437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505)⟩,⟨powerIntervalFromScaled (57789283253794209/100000000000000000:ℚ) (4483234257305,4488482370596), powerIntervalFromScaled (703982373466959183/1000000000000000000:ℚ) (5983958014638,5988440792484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879)⟩,⟨powerIntervalFromScaled (55830145590054209/100000000000000000:ℚ) (4262637209339,4267941122116), powerIntervalFromScaled (690018883816959183/1000000000000000000:ℚ) (5811116422979,5815718293683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2404747175767,2420592247312), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (249112905045228563/500000000000000000:ℚ) (3608658366972,3614026237932), powerIntervalFromScaled (127326106328455673/200000000000000000:ℚ) (5165288951894,5170267599651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (306924637079778563/500000000000000000:ℚ) (4897136223189,4902237511170), powerIntervalFromScaled (147434932420755673/200000000000000000:ℚ) (6401185298242,6405351007422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648)⟩,⟨powerIntervalFromScaled (293853975697378563/500000000000000000:ℚ) (4595067775224,4600281504906), powerIntervalFromScaled (143532831507435673/200000000000000000:ℚ) (6154859376483,6159217243300)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3361902417174,3378833091356)⟩,⟨powerIntervalFromScaled (537478985305588151/1000000000000000000:ℚ) (4032077253034,4037421673689), powerIntervalFromScaled (303743671080245103/500000000000000000:ℚ) (4823063605801,4828195046653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764)⟩,⟨powerIntervalFromScaled (660588319064788151/1000000000000000000:ℚ) (5452121948834,5456946968453), powerIntervalFromScaled (361444938993795103/500000000000000000:ℚ) (6220535398704,6224843413209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712)⟩,⟨powerIntervalFromScaled (630789567669988151/1000000000000000000:ℚ) (5096105829422,5101118103995), powerIntervalFromScaled (348410839546945103/500000000000000000:ℚ) (5895121897038,5899666807740)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3361902417174,3378833091356), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3538297416396,3555278480162)⟩,⟨powerIntervalFromScaled (138167007341600783/250000000000000000:ℚ) (4199860556105,4205177342285), powerIntervalFromScaled (29455632594691559/50000000000000000:ℚ) (4611144128337,4616352586792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2270949017934,2286515610837)⟩,⟨powerIntervalFromScaled (169886079074725783/250000000000000000:ℚ) (5682518165426,5687203795012), powerIntervalFromScaled (35602646191411559/50000000000000000:ℚ) (6084584397875,6088994476605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2587587160447,2603757539839)⟩,⟨powerIntervalFromScaled (161955030849675783/250000000000000000:ℚ) (5298644967083,5303555000987), powerIntervalFromScaled (34115975337291559/50000000000000000:ℚ) (5716500971512,5721164875769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3538297416396,3555278480162), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3719565473592,3736556093916)⟩,⟨powerIntervalFromScaled (110007771205030467/200000000000000000:ℚ) (4170663157570,4175985466260), powerIntervalFromScaled (73289049757334323/125000000000000000:ℚ) (4579113714518,4584332594268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2270949017934,2286515610837), powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178)⟩,⟨powerIntervalFromScaled (136139528359790467/200000000000000000:ℚ) (5696633098093,5701309739812), powerIntervalFromScaled (89130904738109323/125000000000000000:ℚ) (6097018541774,6101419468094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2587587160447,2603757539839), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056)⟩,⟨powerIntervalFromScaled (129396623942230467/200000000000000000:ℚ) (5288632498870,5293547855764), powerIntervalFromScaled (85172927956696823/125000000000000000:ℚ) (5705031266437,5709702536321)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3719565473592,3736556093916), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3905725700742,3922683767600)⟩,⟨powerIntervalFromScaled (546316918780009201/1000000000000000000:ℚ) (4129440830919,4134770428649), powerIntervalFromScaled (582417493886008349/1000000000000000000:ℚ) (4534679929002,4539912724217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503)⟩,⟨powerIntervalFromScaled (680773419589709201/1000000000000000000:ℚ) (5697560889755,5702236938904), powerIntervalFromScaled (712963541554808349/1000000000000000000:ℚ) (6095971588585,6100373286963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2919208214894,2935819080718)⟩,⟨powerIntervalFromScaled (645003387468209201/1000000000000000000:ℚ) (5264974264491,5269902089093), powerIntervalFromScaled (679303705247808349/1000000000000000000:ℚ) (5679574853090,5684262350434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3905725700742,3922683767600), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4096796852068,4113678998357)⟩,⟨powerIntervalFromScaled (541503871264908079/1000000000000000000:ℚ) (4076326454048,4081664558121), powerIntervalFromScaled (577429772184864319/1000000000000000000:ℚ) (4477979719992,4483229349557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010)⟩,⟨powerIntervalFromScaled (679772988799608079/1000000000000000000:ℚ) (5685315884780,5689999736937), powerIntervalFromScaled (711803319088264319/1000000000000000000:ℚ) (6081464290348,6085876659890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2919208214894,2935819080718), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017)⟩,⟨powerIntervalFromScaled (641881979398908079/1000000000000000000:ℚ) (5227741015472,5232688147614), powerIntervalFromScaled (676081520769664319/1000000000000000000:ℚ) (5640205520441,5644917786469)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4096796852068,4113678998357), powerIntervalFromScaled (69615561619/102789888000:ℚ) (4292797338474,4309558959202)⟩,⟨powerIntervalFromScaled (267800751623499379/500000000000000000:ℚ) (4011488741370,4016835860135), powerIntervalFromScaled (11427024370189881/20000000000000000:ℚ) (4409185023936,4414453672013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359)⟩,⟨powerIntervalFromScaled (338848919315649379/500000000000000000:ℚ) (5659943202070,5664643100290), powerIntervalFromScaled (14191364466173881/20000000000000000:ℚ) (6053547746062,6057980508233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017), powerIntervalFromScaled (40954383353/68526592000:ℚ) (3272483974897,3289372944296)⟩,⟨powerIntervalFromScaled (318810052368799379/500000000000000000:ℚ) (5177039133054,5182011934894), powerIntervalFromScaled (13434364302743881/20000000000000000:ℚ) (5587032077342,5591777160436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (69615561619/102789888000:ℚ) (4292797338474,4309558959202), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4493745241104,4510340511886)⟩,⟨powerIntervalFromScaled (528611746527691451/1000000000000000000:ℚ) (3935132921287,3940488694797), powerIntervalFromScaled (112836795618031719/200000000000000000:ℚ) (4328503390544,4333792347550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359), powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888)⟩,⟨powerIntervalFromScaled (674549613327491451/1000000000000000000:ℚ) (5621518770278,5626242652828), powerIntervalFromScaled (141252016273291719/200000000000000000:ℚ) (6012303445757,6016765992699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/68526592000:ℚ) (3272483974897,3289372944296), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343)⟩,⟨powerIntervalFromScaled (632219133881991451/1000000000000000000:ℚ) (5113010987087,5118015170504), powerIntervalFromScaled (133243062889571719/200000000000000000:ℚ) (5520198690241,5524983973927)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4493745241104,4510340511886), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4910554046565,4926674355375)⟩,⟨powerIntervalFromScaled (499473268081282913/1000000000000000000:ℚ) (3621884422214,3627252615070), powerIntervalFromScaled (567184173739479593/1000000000000000000:ℚ) (4362219207411,4367499941933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408)⟩,⟨powerIntervalFromScaled (653136048177982913/1000000000000000000:ℚ) (5362375199387,5367250707783), powerIntervalFromScaled (713134711684479593/1000000000000000000:ℚ) (6098112807432,6102512926525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3843423944257,3860397556268)⟩,⟨powerIntervalFromScaled (606100947991982913/1000000000000000000:ℚ) (4806969152608,4812106926624), powerIntervalFromScaled (670828342578679593/1000000000000000000:ℚ) (5576207225707,5580958899446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4910554046565,4926674355375), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5347361788685,5362809640064)⟩,⟨powerIntervalFromScaled (239542334986340517/500000000000000000:ℚ) (3407650093234,3413004215062), powerIntervalFromScaled (68283334676039613/125000000000000000:ℚ) (4128885269381,4134214961263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766)⟩,⟨powerIntervalFromScaled (320263228251240517/500000000000000000:ℚ) (5211597926627,5216553309911), powerIntervalFromScaled (87501367360452113/125000000000000000:ℚ) (5934636157920,5939153671115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3843423944257,3860397556268), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744)⟩,⟨powerIntervalFromScaled (294259753102340517/500000000000000000:ℚ) (4604353596220,4609564291187), powerIntervalFromScaled (81622460954889613/125000000000000000:ℚ) (5360497223703,5365373765333)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5347361788685,5362809640064), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733)⟩,⟨powerIntervalFromScaled (203383420012171109/500000000000000000:ℚ) (2682174295201,2687326567132), powerIntervalFromScaled (537271215695730903/1000000000000000000:ℚ) (4029797205792,4035141932809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766), powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988)⟩,⟨powerIntervalFromScaled (291960709999421109/500000000000000000:ℚ) (4551820743483,4557048245518), powerIntervalFromScaled (698867197726830903/1000000000000000000:ℚ) (5920455838416,5924983227883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218)⟩,⟨powerIntervalFromScaled (260580583987921109/500000000000000000:ℚ) (3854256289548,3859618873106), powerIntervalFromScaled (646840305933730903/1000000000000000000:ℚ) (5286924719806,5291840981861)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249769709313912769/500000000000000000:ℚ) (3622586204529,3627954412495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (338502443135612769/500000000000000000:ℚ) (5651478535469,5656183750031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (307082958122462769/500000000000000000:ℚ) (4900832242706,4905931983156)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16725660735960,16765536873412)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1372159218353/2500000000000:ℚ) (4157633579134,4162958256239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2140887392251/5000000000000:ℚ) (2891207705029,2896444505841)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16725660735960,16765536873412), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20186628979194,20252383069413)⟩,⟨powerIntervalFromScaled (409326777214782913/1000000000000000000:ℚ) (2706904949442,2712068426905), powerIntervalFromScaled (841865701505530903/1000000000000000000:ℚ) (7773793660399,7776649066571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225)⟩,⟨powerIntervalFromScaled (100280874387882913/1000000000000000000:ℚ) (345795303018,347496120941), powerIntervalFromScaled (495845572286730903/1000000000000000000:ℚ) (3583464648659,3588831710651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974)⟩,⟨powerIntervalFromScaled (289462075319582913/1000000000000000000:ℚ) (1630529108959,1634847450572), powerIntervalFromScaled (729978756461630903/1000000000000000000:ℚ) (6309979043093,6314217541069)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20186628979194,20252383069413), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22048706479003,22129563754136)⟩,⟨powerIntervalFromScaled (701868193459409201/1000000000000000000:ℚ) (5957685607497,5962186961965), powerIntervalFromScaled (190208017470231719/200000000000000000:ℚ) (9291924790569,9292919992207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18440339058784,18492656964753)⟩,⟨powerIntervalFromScaled (358417262900009201/1000000000000000000:ℚ) (2228884132942,2233768644190), powerIntervalFromScaled (117469881682571719/200000000000000000:ℚ) (4590967211452,4596182272543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20998838422061,21071085852942)⟩,⟨powerIntervalFromScaled (590844049532409201/1000000000000000000:ℚ) (4630983855895,4636185696551), powerIntervalFromScaled (169038459446351719/200000000000000000:ℚ) (7818773751627,7821579870805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22048706479003,22129563754136), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927)⟩,⟨powerIntervalFromScaled (824852942341488151/1000000000000000000:ℚ) (7545047139989,7548147281829), powerIntervalFromScaled (136804694886371823/125000000000000000:ℚ) (11409099096950,11411295851755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18440339058784,18492656964753), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (464016200319588151/1000000000000000000:ℚ) (3251998521716,3257330163813), powerIntervalFromScaled (89118823024234323/125000000000000000:ℚ) (6095809510733,6100211328609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20998838422061,21071085852942), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847)⟩,⟨powerIntervalFromScaled (719866136647288151/1000000000000000000:ℚ) (6182506603653,6186843608290), powerIntervalFromScaled (124467581222871823/125000000000000000:ℚ) (9937748768671,9937839268222)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26038933219370,26154557046489)⟩,⟨powerIntervalFromScaled (473405632951478563/500000000000000000:ℚ) (9231542172166,9232618686920), powerIntervalFromScaled (247436190773575673/200000000000000000:ℚ) (13646748314301,13652946407462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426)⟩,⟨powerIntervalFromScaled (284236146769578563/500000000000000000:ℚ) (4376720313514,4381997394544), powerIntervalFromScaled (167555226712315673/200000000000000000:ℚ) (7718609823056,7721525178868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348)⟩,⟨powerIntervalFromScaled (424478591504628563/500000000000000000:ℚ) (7869779071841,7872528845920), powerIntervalFromScaled (229351967210755673/200000000000000000:ℚ) (12214597031813,12218166148896)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26038933219370,26154557046489), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27092323223697,27217621237770)⟩,⟨powerIntervalFromScaled (277615600241645279/250000000000000000:ℚ) (11653956116484,11656561504117), powerIntervalFromScaled (1270511538456059183/1000000000000000000:ℚ) (14187145583332,14194394150604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426), powerIntervalFromScaled (296642737/201548800:ℚ) (23044302419761,23133540290888)⟩,⟨powerIntervalFromScaled (178627177728770279/250000000000000000:ℚ) (6115309197298,6119696593265), powerIntervalFromScaled (862103443767859183/1000000000000000000:ℚ) (8048700358449,8051248692852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26241577311518,26359046970962)⟩,⟨powerIntervalFromScaled (255212159766320279/250000000000000000:ℚ) (10306020700169,10306474408148), powerIntervalFromScaled (1184654111775259183/1000000000000000000:ℚ) (12808690454962,12813321867690)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27092323223697,27217621237770), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28168179937475,28303556008164)⟩,⟨powerIntervalFromScaled (117294965665814209/100000000000000000:ℚ) (12624243146074,12628540344467), powerIntervalFromScaled (334706578781557789/250000000000000000:ℚ) (15315194169592,15324731341142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (23044302419761,23133540290888), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272)⟩,⟨powerIntervalFromScaled (76814757626454209/100000000000000000:ℚ) (6798448109294,6802275030481), powerIntervalFromScaled (230346499909257789/250000000000000000:ℚ) (8871139135680,8872688885625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26241577311518,26359046970962), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576)⟩,⟨powerIntervalFromScaled (108787506544024209/100000000000000000:ℚ) (11309299751052,11311332150356), powerIntervalFromScaled (314454620341857789/250000000000000000:ℚ) (13980569762969,13987413149011)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28168179937475,28303556008164), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29266568265459,29412431564940)⟩,⟨powerIntervalFromScaled (617562115266034777/500000000000000000:ℚ) (13613619573932,13619754274661), powerIntervalFromScaled (28137527704537139/20000000000000000:ℚ) (16465565451664,16477561801315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592)⟩,⟨powerIntervalFromScaled (410723493589384777/500000000000000000:ℚ) (7499512482769,7502660146000), powerIntervalFromScaled (19607506973841139/20000000000000000:ℚ) (9714207464364,9714618237208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297)⟩,⟨powerIntervalFromScaled (577435018256834777/500000000000000000:ℚ) (12340996143808,12344787802015), powerIntervalFromScaled (26620110669251139/20000000000000000:ℚ) (15184678577110,15193944559070)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29266568265459,29412431564940), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29824231802235,29975493794436)⟩,⟨powerIntervalFromScaled (1321291455627185147/1000000000000000000:ℚ) (15023058634764,15031991074333), powerIntervalFromScaled (708881959687373427/500000000000000000:ℚ) (16652041222739,16664447510284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25553839034274,25665074301305)⟩,⟨powerIntervalFromScaled (898712694299685147/1000000000000000000:ℚ) (8553602411793,8555551463134), powerIntervalFromScaled (493360985030823427/500000000000000000:ℚ) (9806345824727,9806625486385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297), powerIntervalFromScaled (337086078367/205579776000:ℚ) (29099298837917,29243552457372)⟩,⟨powerIntervalFromScaled (1246140261386985147/1000000000000000000:ℚ) (13791356556831,13797832734639), powerIntervalFromScaled (672284892834173427/500000000000000000:ℚ) (15411267077386,15421004913277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29824231802235,29975493794436), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30387552145379,30544317081699)⟩,⟨powerIntervalFromScaled (1352738902434982113/1000000000000000000:ℚ) (15548240567065,15558266009356), powerIntervalFromScaled (1450962198584970927/1000000000000000000:ℚ) (17224713055790,17238397234810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25553839034274,25665074301305), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261)⟩,⟨powerIntervalFromScaled (925699625638882113/1000000000000000000:ℚ) (8931964344315,8933435698963), powerIntervalFromScaled (1015372372041170927/1000000000000000000:ℚ) (10225357370881,10225690180666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (29099298837917,29243552457372), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739)⟩,⟨powerIntervalFromScaled (1280245606003182113/1000000000000000000:ℚ) (14346210807689,14353774371045), powerIntervalFromScaled (1380517173788970927/1000000000000000000:ℚ) (16016853810519,16027876473734)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30387552145379,30544317081699), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30956537141099,31118909917329)⟩,⟨powerIntervalFromScaled (34602558629410847/25000000000000000:ℚ) (16077653942670,16088807473426), powerIntervalFromScaled (1484084134138337637/1000000000000000000:ℚ) (17802117618102,17817118467804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26596741393622,26717463752128)⟩,⟨powerIntervalFromScaled (23814902861210847/25000000000000000:ℚ) (9314174367260,9315139462647), powerIntervalFromScaled (1043939517618237637/1000000000000000000:ℚ) (10648329570435,10649306519851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30286898375221,30442676440004)⟩,⟨powerIntervalFromScaled (32858452499475847/25000000000000000:ℚ) (14907706329950,14916402266329), powerIntervalFromScaled (1416460786405837637/1000000000000000000:ℚ) (16629686987523,16642043970852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30956537141099,31118909917329), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31531194578954,31699280731354)⟩,⟨powerIntervalFromScaled (707690114029212461/500000000000000000:ℚ) (16611158033010,16623474182449), powerIntervalFromScaled (379282002655408163/250000000000000000:ℚ) (18384109909094,18400465635285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26596741393622,26717463752128), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609)⟩,⟨powerIntervalFromScaled (489700326655362461/500000000000000000:ℚ) (9700081527739,9700512289316), powerIntervalFromScaled (268105435561783163/250000000000000000:ℚ) (11075388750340,11077040999690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30286898375221,30442676440004), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193)⟩,⟨powerIntervalFromScaled (674208175735312461/500000000000000000:ℚ) (15475715713039,15485588652244), powerIntervalFromScaled (363099770901383163/250000000000000000:ℚ) (17249636985138,17263377420459)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31531194578954,31699280731354), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32111532192749,32285437894176)⟩,⟨powerIntervalFromScaled (1446571032916763117/1000000000000000000:ℚ) (17148615250048,17162127994147), powerIntervalFromScaled (12400737235843421/8000000000000000:ℚ) (18970548012379,18988296248231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27662079757999,27792690573601)⟩,⟨powerIntervalFromScaled (1006111771647963117/1000000000000000000:ℚ) (10089408156482,10089539315565), powerIntervalFromScaled (8806539379383421/8000000000000000:ℚ) (11506385825096,11508744026806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31500046794405,31667822005069)⟩,⟨powerIntervalFromScaled (1382479004578563117/1000000000000000000:ℚ) (16050115064449,16061209278150), powerIntervalFromScaled (11906644524557821/8000000000000000:ℚ) (17876577590739,17891750248101)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32111532192749,32285437894176), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32403833467404,32580688956060)⟩,⟨powerIntervalFromScaled (745610623778719049/500000000000000000:ℚ) (17927320932607,17942610934517), powerIntervalFromScaled (1553304856041321829/1000000000000000000:ℚ) (19028012500699,19045898628353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27662079757999,27792690573601), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27931927657049,28065073926927)⟩,⟨powerIntervalFromScaled (523138002041219049/500000000000000000:ℚ) (10683162721460,10684193826727), powerIntervalFromScaled (1101743353128021829/1000000000000000000:ℚ) (11520527010024,11522908779377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31500046794405,31667822005069), powerIntervalFromScaled (702525191363/411159552000:ℚ) (31807334660024,31978183735879)⟩,⟨powerIntervalFromScaled (715036353861519049/500000000000000000:ℚ) (16863655490514,16876530679557), powerIntervalFromScaled (1493054334023221829/1000000000000000000:ℚ) (17959522629179,17974887206959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32403833467404,32580688956060), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32697557661395,32877389717493)⟩,⟨powerIntervalFromScaled (301380681011012221/200000000000000000:ℚ) (18203396355479,18219328453281), powerIntervalFromScaled (1569570159677029757/1000000000000000000:ℚ) (19319784131119,19338374297952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27931927657049,28065073926927), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309)⟩,⟨powerIntervalFromScaled (211942564803912221/200000000000000000:ℚ) (10884178378988,10885525236598), powerIntervalFromScaled (1115720201358629757/1000000000000000000:ℚ) (11734651052635,11737392765740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (702525191363/411159552000:ℚ) (31807334660024,31978183735879), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410)⟩,⟨powerIntervalFromScaled (289450704863412221/200000000000000000:ℚ) (17160435678252,17173975019318), powerIntervalFromScaled (1510848998268729757/1000000000000000000:ℚ) (18273065528836,18289160635338)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32697557661395,32877389717493), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32992705726147,33175541208413)⟩,⟨powerIntervalFromScaled (1522563155545935889/1000000000000000000:ℚ) (18480401675857,18496984192640), powerIntervalFromScaled (317162884765799511/200000000000000000:ℚ) (19612572360014,19631875503874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309), powerIntervalFromScaled (889928211/548212736:ℚ) (28475846519892,28614140286034)⟩,⟨powerIntervalFromScaled (1073125680245535889/1000000000000000000:ℚ) (11086010424585,11087679780696), powerIntervalFromScaled (225934866318219511/200000000000000000:ℚ) (11949663758272,11952772660661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410), powerIntervalFromScaled (9451011543/5482127360:ℚ) (32426719383871,32603806349966)⟩,⟨powerIntervalFromScaled (1464429903467735889/1000000000000000000:ℚ) (17458766645254,17472981180759), powerIntervalFromScaled (305728187596859511/200000000000000000:ℚ) (18588266477962,18605103914672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32992705726147,33175541208413), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33289278609761,33475144455200)⟩,⟨powerIntervalFromScaled (1538200320863696977/1000000000000000000:ℚ) (18758320697998,18775561887606), powerIntervalFromScaled (50063670473976047/31250000000000000:ℚ) (19906360567403,19926385555445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28475846519892,28614140286034), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353)⟩,⟨powerIntervalFromScaled (1086514400238196977/1000000000000000000:ℚ) (11288642035529,11290640575040), powerIntervalFromScaled (8934418410019793/7812500000000000:ℚ) (12165547946687,12169031221136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (32426719383871,32603806349966), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257)⟩,⟨powerIntervalFromScaled (1481601686636096977/1000000000000000000:ℚ) (17758634039561,17773534766735), powerIntervalFromScaled (12081484226351043/7812500000000000:ℚ) (18905110885434,18922702408695)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33289278609761,33475144455200), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33587277257036,33776200480703)⟩,⟨powerIntervalFromScaled (1553814724866112689/1000000000000000000:ℚ) (19037137389039,19055045436172), powerIntervalFromScaled (809119531278217951/500000000000000000:ℚ) (20201132294799,20221887923553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353), powerIntervalFromScaled (67337901299/41115955200:ℚ) (29025402836002,29168946763523)⟩,⟨powerIntervalFromScaled (1099878813454512689/1000000000000000000:ℚ) (11492056606042,11494390952665), powerIntervalFromScaled (578756845419217951/500000000000000000:ℚ) (12382286650610,12386151417184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257), powerIntervalFromScaled (715126540087/411159552000:ℚ) (33052523727762,33235969426436)⟩,⟨powerIntervalFromScaled (1498768717210612689/1000000000000000000:ℚ) (18060023684744,18075621555633), powerIntervalFromScaled (782107978564867951/500000000000000000:ℚ) (19223584333136,19241941654122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33587277257036,33776200480703), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33886702609496,34078710304267)⟩,⟨powerIntervalFromScaled (392351548348326307/250000000000000000:ℚ) (19316835875302,19335418895624), powerIntervalFromScaled (326883811402243463/200000000000000000:ℚ) (20496871241601,20518366237056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (29025402836002,29168946763523), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828)⟩,⟨powerIntervalFromScaled (278304687822476307/250000000000000000:ℚ) (11696237741065,11698914457400), powerIntervalFromScaled (234279710313463463/200000000000000000:ℚ) (12599863109734,12604116425841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (33052523727762,33235969426436), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133)⟩,⟨powerIntervalFromScaled (378982710116476307/250000000000000000:ℚ) (18362921575160,18379227496629), powerIntervalFromScaled (316399739679563463/200000000000000000:ℚ) (19543672571364,19562807356059)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33886702609496,34078710304267), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34187555605416,34382674941759)⟩,⟨powerIntervalFromScaled (1584974554227936767/1000000000000000000:ℚ) (19597400438746,19616666478992), powerIntervalFromScaled (82528862582606549/50000000000000000:ℚ) (20793561261618,20815804279299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29580604593406,29729502001620)⟩,⟨powerIntervalFromScaled (1126534047038536767/1000000000000000000:ℚ) (11901169250310,11904194837926), powerIntervalFromScaled (59262997881911549/50000000000000000:ℚ) (12818260764999,12822909625447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33684756788022,33874682812498)⟩,⟨powerIntervalFromScaled (1533087903524136767/1000000000000000000:ℚ) (18667313871411,18684338705152), powerIntervalFromScaled (79988901936301549/50000000000000000:ℚ) (19865361514409,19885285383588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34187555605416,34382674941759), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34489837179840,34688095405595)⟩,⟨powerIntervalFromScaled (32010392741119443/20000000000000000:ℚ) (19878815513536,19898772551620), powerIntervalFromScaled (833356730831462449/500000000000000000:ℚ) (21091186359704,21114185984753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29580604593406,29729502001620), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345)⟩,⟨powerIntervalFromScaled (22796490717099443/20000000000000000:ℚ) (12106835142569,12110216042086), powerIntervalFromScaled (599548865018962449/500000000000000000:ℚ) (13037463253084,13042514590143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33684756788022,33874682812498), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230)⟩,⟨powerIntervalFromScaled (31004795106331443/20000000000000000:ℚ) (18973186895972,18990941458513), powerIntervalFromScaled (808776907013212449/500000000000000000:ℚ) (20188637236291,20209361765503)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34489837179840,34688095405595), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34793548264616,34994972704765)⟩,⟨powerIntervalFromScaled (161604127342810759/100000000000000000:ℚ) (20161065682715,20181721627846), powerIntervalFromScaled (841413752124643731/500000000000000000:ℚ) (21389730688512,21413495435778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30141459721230,30295814579579)⟩,⟨powerIntervalFromScaled (115309005471610759/100000000000000000:ℚ) (12313219620254,12316962211432), powerIntervalFromScaled (606455845865343731/500000000000000000:ℚ) (13257454401162,13262915084629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34323427593902,34519956283613)⟩,⟨powerIntervalFromScaled (156738624654630759/100000000000000000:ℚ) (19280527128986,19299022191703), powerIntervalFromScaled (817662931067043731/500000000000000000:ℚ) (20513485966669,20535022686222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34793548264616,34994972704765), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35098689788409,35303307844859)⟩,⟨powerIntervalFromScaled (1631539296723801519/1000000000000000000:ℚ) (20444135675028,20465498367817), powerIntervalFromScaled (1698919198599046313/1000000000000000000:ℚ) (21689178545374,21713716859497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30141459721230,30295814579579), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053)⟩,⟨powerIntervalFromScaled (1166330442385201519/1000000000000000000:ℚ) (12520307074185,12524417676015), powerIntervalFromScaled (1226701667618446313/1000000000000000000:ℚ) (13478218221852,13484095059123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34323427593902,34519956283613), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559)⟩,⟨powerIntervalFromScaled (1584527229652401519/1000000000000000000:ℚ) (19589321204222,19608567493352), powerIntervalFromScaled (1653094022769046313/1000000000000000000:ℚ) (20839894086924,20862254481879)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35098689788409,35303307844859), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35405262676731,35613101828092)⟩,⟨powerIntervalFromScaled (1647013542114796973/1000000000000000000:ℚ) (20728010361816,20750087574398), powerIntervalFromScaled (26796693216292473/15625000000000000:ℚ) (21989514369259,22014834624762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30707976090640,30867893014688)⟩,⟨powerIntervalFromScaled (1179545539376696973/1000000000000000000:ℚ) (12728082078594,12732566949394), powerIntervalFromScaled (19382304445348723/15625000000000000:ℚ) (13699738908395,13706038644537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34968545108649,35171799544632)⟩,⟨powerIntervalFromScaled (1601662558775196973/1000000000000000000:ℚ) (19899555905194,19919564101853), powerIntervalFromScaled (26107158398386223/15625000000000000:ℚ) (21167848126348,21191043636507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35405262676731,35613101828092), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35713267851963,35924355653327)⟩,⟨powerIntervalFromScaled (1662463846530343977/1000000000000000000:ℚ) (21012674754038,21035474190184), powerIntervalFromScaled (865517414507944557/500000000000000000:ℚ) (22290722737854,22316833239233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30707976090640,30867893014688), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623)⟩,⟨powerIntervalFromScaled (1192735187921243977/1000000000000000000:ℚ) (12936529386320,12941394723832), powerIntervalFromScaled (627104485522744557/500000000000000000:ℚ) (13922000830016,13928730147842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34968545108649,35171799544632), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089)⟩,⟨powerIntervalFromScaled (1618792089722143977/1000000000000000000:ℚ) (20211218161413,20231998901613), powerIntervalFromScaled (844309024846044557/500000000000000000:ℚ) (21497334758511,21521376778413)⟩⟩])

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (213/256:ℚ) (6709698641068,6722048140097)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35713267851963,35924355653327), powerIntervalFromScaled (247569376627/137053184000:ℚ) (35867807834565,36080530317930)⟩,⟨powerIntervalFromScaled (1685598138485701407/1000000000000000000:ℚ) (21441195349131,21465092611158), powerIntervalFromScaled (1352659697816421/781250000000000:ℚ) (22297675423910,22323804236940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623), powerIntervalFromScaled (139125443653/82231910400:ℚ) (31136583260294,31300740774032)⟩,⟨powerIntervalFromScaled (1213607321795201407/1000000000000000000:ℚ) (13268563177244,13274044673677), powerIntervalFromScaled (3916954558797559/3125000000000000:ℚ) (13909297589048,13916002213709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089), powerIntervalFromScaled (1477508137889/822319104000:ℚ) (35456619252698,35664999213872)⟩,⟨powerIntervalFromScaled (1643623769796901407/1000000000000000000:ℚ) (20665719487581,20687639422241), powerIntervalFromScaled (5280785321247559/3125000000000000:ℚ) (21520273944679,21544375176066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6709698641068,6722048140097), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (35867807834565,36080530317930), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36022706233380,36237070316102)⟩,⟨powerIntervalFromScaled (423336011720962943/250000000000000000:ℚ) (21585282767577,21609551996544), powerIntervalFromScaled (434842756388900677/250000000000000000:ℚ) (22447710946641,22474235687755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139125443653/82231910400:ℚ) (31136583260294,31300740774032), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31280161515764,31445745763244)⟩,⟨powerIntervalFromScaled (305055397364187943/250000000000000000:ℚ) (13374335369777,13380015716873), powerIntervalFromScaled (315059642567450677/250000000000000000:ℚ) (14019882218627,14026802370650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1477508137889/822319104000:ℚ) (35456619252698,35664999213872), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35620118230560,35830222230911)⟩,⟨powerIntervalFromScaled (413056297174287943/250000000000000000:ℚ) (20823895496433,20846215344290), powerIntervalFromScaled (424671554259125677/250000000000000000:ℚ) (21684833665853,21709360712319)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (215/256:ℚ) (6847164051780,6859125487630)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36022706233380,36237070316102), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36177963162835,36393975771770)⟩,⟨powerIntervalFromScaled (170108390122345253/100000000000000000:ℚ) (21729561269010,21754204369341), powerIntervalFromScaled (873665920454832131/500000000000000000:ℚ) (22597953960341,22624876648559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31280161515764,31445745763244), powerIntervalFromScaled (46572909709/27410636800:ℚ) (31424094572359,31591112172102)⟩,⟨powerIntervalFromScaled (122682942946185253/100000000000000000:ℚ) (13480268933733,13486149661664), powerIntervalFromScaled (633522740471432131/500000000000000000:ℚ) (14130641674581,14137778974116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35620118230560,35830222230911), powerIntervalFromScaled (494602937417/274106368000:ℚ) (35784021236324,35995857060293)⟩,⟨powerIntervalFromScaled (166082510094145253/100000000000000000:ℚ) (20982423629467,21005146045835), powerIntervalFromScaled (853759984880982131/500000000000000000:ℚ) (21849766563822,21874722225764)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6847164051780,6859125487630), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36177963162835,36393975771770), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36333578737167,36551246808655)⟩,⟨powerIntervalFromScaled (854408840842296059/500000000000000000:ℚ) (21874029025774,21899047893357), powerIntervalFromScaled (87764341895516059/50000000000000000:ℚ) (22748402591583,22775725237239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46572909709/27410636800:ℚ) (31424094572359,31591112172102), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216)⟩,⟨powerIntervalFromScaled (616715411318496059/500000000000000000:ℚ) (13586362023497,13592444654865), powerIntervalFromScaled (63692308508321059/50000000000000000:ℚ) (14241574069406,14248930128888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (494602937417/274106368000:ℚ) (35784021236324,35995857060293), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839)⟩,⟨powerIntervalFromScaled (834711744516746059/500000000000000000:ℚ) (21141302302046,21164429936588), powerIntervalFromScaled (85817627106436059/50000000000000000:ℚ) (22015071027407,22040458099585)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (217/256:ℚ) (6986133778090,6997690013803)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36333578737167,36551246808655), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36489553070421,36708883550275)⟩,⟨powerIntervalFromScaled (1716545368550149493/1000000000000000000:ℚ) (22018684218285,22044080740486), powerIntervalFromScaled (881617997655263263/500000000000000000:ℚ) (22899054974972,22926779579721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216), powerIntervalFromScaled (140312014601/82231910400:ℚ) (31713025571416,31882929770968)⟩,⟨powerIntervalFromScaled (1240025749909149493/1000000000000000000:ℚ) (13692612803567,13698898853415), powerIntervalFromScaled (640320308689913263/500000000000000000:ℚ) (14352677525633,14360253949788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839), powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36113039880991,36328362751110)⟩,⟨powerIntervalFromScaled (1678020335574449493/1000000000000000000:ℚ) (21300529937844,21324065434574), powerIntervalFromScaled (862591957697013263/500000000000000000:ℚ) (22180745453671,22206566725206)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6986133778090,6997690013803), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36489553070421,36708883550275), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36645886276452,36866886119945)⟩,⟨powerIntervalFromScaled (1724266942204804749/1000000000000000000:ℚ) (22163525034958,22189301090623), powerIntervalFromScaled (177117929197306879/100000000000000000:ℚ) (23049909253086,23078037809913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140312014601/82231910400:ℚ) (31713025571416,31882929770968), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31858023754585,32029381221509)⟩,⟨powerIntervalFromScaled (1246614192304304749/1000000000000000000:ℚ) (13799019448429,13805510424244), powerIntervalFromScaled (128742880212946879/100000000000000000:ℚ) (14463950175717,14471748561565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36113039880991,36328362751110), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36278155793998,36495233909404)⟩,⟨powerIntervalFromScaled (1686615623261804749/1000000000000000000:ℚ) (21460104968742,21484050966024), powerIntervalFromScaled (173401407091896879/100000000000000000:ℚ) (22346788247832,22373046502208)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (219/256:ℚ) (7126610189812,7137743923519)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36645886276452,36866886119945), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36802578468925,37025254640776)⟩,⟨powerIntervalFromScaled (1731982383133885889/1000000000000000000:ℚ) (22308549672118,22334707131583), powerIntervalFromScaled (177911670686799097/100000000000000000:ℚ) (23200963576372,23229498069595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31858023754585,32029381221509), powerIntervalFromScaled (5636212003/3289276416:ℚ) (32003377220295,32176194612764)⟩,⟨powerIntervalFromScaled (1253196130947185889/1000000000000000000:ℚ) (13905580142439,13912277544160), powerIntervalFromScaled (129421070406679097/100000000000000000:ℚ) (14575390161898,14583412098764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36278155793998,36495233909404), powerIntervalFromScaled (59856406439/32892764160:ℚ) (36443676283117,36662517473761)⟩,⟨powerIntervalFromScaled (1695209334888485889/1000000000000000000:ℚ) (21620025834732,21644384965287), powerIntervalFromScaled (174284299016649097/100000000000000000:ℚ) (22513197823149,22539895838214)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7126610189812,7137743923519), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36802578468925,37025254640776), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36959629761318,37183989235678)⟩,⟨powerIntervalFromScaled (86984583596140249/50000000000000000:ℚ) (22453756333929,22480297059031), powerIntervalFromScaled (446762054768222643/250000000000000000:ℚ) (23352216103089,23381158508366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (32003377220295,32176194612764), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428)⟩,⟨powerIntervalFromScaled (62988577352990249/50000000000000000:ℚ) (14012293079698,14019198399725), powerIntervalFromScaled (325246575736972643/250000000000000000:ℚ) (14686995636103,14695242705615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/32892764160:ℚ) (36443676283117,36662517473761), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960)⟩,⟨powerIntervalFromScaled (85190072667100249/50000000000000000:ℚ) (21780290983826,21805065874728), powerIntervalFromScaled (437917663675272643/250000000000000000:ℚ) (22679972600844,22707113148807)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (221/256:ℚ) (7268595638698,7279289404676)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36959629761318,37183989235678), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37117040266920,37343090027360)⟩,⟨powerIntervalFromScaled (436848697313973039/250000000000000000:ℚ) (22599143232321,22626069076399), powerIntervalFromScaled (897486903885783191/500000000000000000:ℚ) (23503664999230,23533017283567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428), powerIntervalFromScaled (47166195183/27410636800:ℚ) (32295150478410,32470907735973)⟩,⟨powerIntervalFromScaled (316585105490198039/250000000000000000:ℚ) (14119156463942,14126271187140), powerIntervalFromScaled (653877789316433191/500000000000000000:ℚ) (14798764759826,14807238535928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960), powerIntervalFromScaled (500903611779/274106368000:ℚ) (36775931535231,36998322411525)⟩,⟨powerIntervalFromScaled (428097990400848039/250000000000000000:ℚ) (21940898871954,21966092144636), powerIntervalFromScaled (880248523094033191/500000000000000000:ℚ) (22847111010011,22874696857446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7268595638698,7279289404676), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37117040266920,37343090027360), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37274810098832,37502557138330)⟩,⟨powerIntervalFromScaled (438772928978879751/250000000000000000:ℚ) (22744708586907,22772021394815), powerIntervalFromScaled (901446726126332619/500000000000000000:ℚ) (23655308438441,23685072560196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (32295150478410,32470907735973), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642)⟩,⟨powerIntervalFromScaled (318225684266129751/250000000000000000:ℚ) (14226168508423,14233494112132), powerIntervalFromScaled (657259255541932619/500000000000000000:ℚ) (14910695704007,14919397752962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (36775931535231,36998322411525), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719)⟩,⟨powerIntervalFromScaled (430245210686654751/250000000000000000:ℚ) (22101847962885,22127462233139), powerIntervalFromScaled (884661073195782619/500000000000000000:ℚ) (23014611487508,23042645395352)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (223/256:ℚ) (7412092458743,7422328628452)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37274810098832,37502557138330), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37432939369971,37662390690897)⟩,⟨powerIntervalFromScaled (440695608195324103/250000000000000000:ℚ) (22890450624916,22918152233031), powerIntervalFromScaled (1810807131909092647/1000000000000000000:ℚ) (23807144601950,23837322510841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642), powerIntervalFromScaled (142091871023/82231910400:ℚ) (32588346301791,32767070175456)⟩,⟨powerIntervalFromScaled (319864618470074103/250000000000000000:ℚ) (14333327435802,14340865389843), powerIntervalFromScaled (1321275080364992647/1000000000000000000:ℚ) (15022786648930,15031718529325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37109806726006,37335778743552)⟩,⟨powerIntervalFromScaled (432392019984349103/250000000000000000:ℚ) (22263136728124,22289174606104), powerIntervalFromScaled (1778145937174592647/1000000000000000000:ℚ) (23182472477885,23210957201439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7412092458743,7422328628452), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37432939369971,37662390690897), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37591428193066,37822590807169)⟩,⟨powerIntervalFromScaled (177046692082923411/100000000000000000:ℚ) (23036367581120,23064459817347), powerIntervalFromScaled (1818714826236910633/1000000000000000000:ℚ) (23959171678498,23989765315612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (32588346301791,32767070175456), powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210)⟩,⟨powerIntervalFromScaled (128600761401123411/100000000000000000:ℚ) (14440631478033,14448383244714), powerIntervalFromScaled (1328025266641010633/1000000000000000000:ℚ) (15135035784113,15144199046869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37109806726006,37335778743552), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778)⟩,⟨powerIntervalFromScaled (173815365643273411/100000000000000000:ℚ) (22424763646838,22451227737059), powerIntervalFromScaled (1786968400497810633/1000000000000000000:ℚ) (23350692433290,23379630722223)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (225/256:ℚ) (7557102966475,7566863749579)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37591428193066,37822590807169), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37750276680660,37983157609060)⟩,⟨powerIntervalFromScaled (1778145161130325749/1000000000000000000:ℚ) (23182457697752,23210942381534), powerIntervalFromScaled (91330825741728587/50000000000000000:ℚ) (24111387864270,24142399162066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210), powerIntervalFromScaled (142685156497/82231910400:ℚ) (32882965643106,33064682962478)⟩,⟨powerIntervalFromScaled (1292550139153325749/1000000000000000000:ℚ) (14548078876254,14556045910380), powerIntervalFromScaled (66738452508818587/50000000000000000:ℚ) (15247441308200,15256837496572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37445302940287,37674887644897)⟩,⟨powerIntervalFromScaled (1746737555579125749/1000000000000000000:ℚ) (22586727205745,22613620107088), powerIntervalFromScaled (89789475920913587/50000000000000000:ℚ) (23519269813383,23548664411725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7557102966475,7566863749579), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37750276680660,37983157609060), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37909484945114,38144091218282)⟩,⟨powerIntervalFromScaled (71432685394011913/40000000000000000:ℚ) (23328719224447,23357598166773), powerIntervalFromScaled (73380487096071229/40000000000000000:ℚ) (24263791362821,24295222245136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (32882965643106,33064682962478), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610)⟩,⟨powerIntervalFromScaled (51963441243795913/40000000000000000:ℚ) (14655667880687,14663851629565), powerIntervalFromScaled (53660256453383229/40000000000000000:ℚ) (15360001428858,15369632078448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37445302940287,37674887644897), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156)⟩,⟨powerIntervalFromScaled (70212790432519913/40000000000000000:ℚ) (22749025899055,22776350204768), powerIntervalFromScaled (72184370923567229/40000000000000000:ℚ) (23688203085254,23718056731406)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37909484945114,38144091218282), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38069053098603,38305391756351)⟩,⟨powerIntervalFromScaled (89674141162438461/50000000000000000:ℚ) (23475150418175,23504425421587), powerIntervalFromScaled (1842401793738403023/1000000000000000000:ℚ) (24416380385002,24448232767062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610), powerIntervalFromScaled (47759480657/27410636800:ℚ) (33179009451687,33363747124736)⟩,⟨powerIntervalFromScaled (65280763585793461/50000000000000000:ℚ) (14763396750531,14771798653981), powerIntervalFromScaled (1348237330576903023/1000000000000000000:ℚ) (15472714362673,15482581001431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156), powerIntervalFromScaled (507204286141/274106368000:ℚ) (37782421259122,38015650286550)⟩,⟨powerIntervalFromScaled (88195012782958461/50000000000000000:ℚ) (22911658228373,22939416526074), powerIntervalFromScaled (1813427646758303023/1000000000000000000:ℚ) (23857490723336,23887806150064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38069053098603,38305391756351), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38228981253119,38467059344590)⟩,⟨powerIntervalFromScaled (225142775959715439/125000000000000000:ℚ) (23621749543157,23651422401759), powerIntervalFromScaled (1850285343744313671/1000000000000000000:ℚ) (24569153148911,24601428937336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (33179009451687,33363747124736), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766)⟩,⟨powerIntervalFromScaled (164017230373265439/125000000000000000:ℚ) (14871263753855,14879885244213), powerIntervalFromScaled (1354961788461913671/1000000000000000000:ℚ) (15585578335054,15595682483286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (37782421259122,38015650286550), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821)⟩,⟨powerIntervalFromScaled (221559877966202939/125000000000000000:ℚ) (23074622702608,23102817574286), powerIntervalFromScaled (1822244621767413671/1000000000000000000:ℚ) (24027131209324,24057911143762)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38228981253119,38467059344590), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38389269520472,38629094104123)⟩,⟨powerIntervalFromScaled (452198817395367667/250000000000000000:ℚ) (23768514870813,23798587370281), powerIntervalFromScaled (1858162807417556849/1000000000000000000:ℚ) (24722107879806,24754808972615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766), powerIntervalFromScaled (28774345489/16446382080:ℚ) (33476478673556,33664263686387)⟩,⟨powerIntervalFromScaled (329663431741467667/250000000000000000:ℚ) (14979267167510,14988109669639), powerIntervalFromScaled (1361679765643956849/1000000000000000000:ℚ) (15698591580121,15708934750499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38121162759787,38358067835464)⟩,⟨powerIntervalFromScaled (445264012180942667/250000000000000000:ℚ) (23237917837913,23266551859929), powerIntervalFromScaled (1831060180551656849/1000000000000000000:ℚ) (24197123032101,24228370195751)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38389269520472,38629094104123), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38549918012291,38791496155881)⟩,⟨powerIntervalFromScaled (227055248811924227/125000000000000000:ℚ) (23915444679691,23945918597276), powerIntervalFromScaled (933017082427134633/500000000000000000:ℚ) (24875242810056,24908371096676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (33476478673556,33664263686387), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073)⟩,⟨powerIntervalFromScaled (165645363225474227/125000000000000000:ℚ) (15087405277015,15096470208312), powerIntervalFromScaled (684195621436734633/500000000000000000:ℚ) (15811752340633,15822336038197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38121162759787,38358067835464), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722)⟩,⟨powerIntervalFromScaled (223703914303361727/125000000000000000:ℚ) (23401542157589,23430617900681), powerIntervalFromScaled (919937152819184633/500000000000000000:ℚ) (24367464687652,24399181796386)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38549918012291,38791496155881), powerIntervalFromScaled (256468658737/137053184000:ℚ) (38710926840021,38954265620599)⟩,⟨powerIntervalFromScaled (1824082352045372631/1000000000000000000:ℚ) (24062537255403,24093414359944), powerIntervalFromScaled (1873899396247139701/1000000000000000000:ℚ) (25028556179062,25062113540333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33775374251449,33966233668074)⟩,⟨powerIntervalFromScaled (1331665361736872631/1000000000000000000:ℚ) (15195676376473,15204965146876), powerIntervalFromScaled (1375096200994639701/1000000000000000000:ℚ) (15925058867865,15935884590030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38461528515820,38702141454591)⟩,⟨powerIntervalFromScaled (1798204804709472631/1000000000000000000:ℚ) (23565494192009,23595014221291), powerIntervalFromScaled (1848686979646339701/1000000000000000000:ℚ) (24538154678990,24570344443051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (38710926840021,38954265620599), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38872296114929,39117402618822)⟩,⟨powerIntervalFromScaled (366343267189271129/200000000000000000:ℚ) (24209790890548,24241072942479), powerIntervalFromScaled (940879240942497041/500000000000000000:ℚ) (25182046233202,25216034541387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33775374251449,33966233668074), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428)⟩,⟨powerIntervalFromScaled (267632215417831129/200000000000000000:ℚ) (15304078768465,15313592780461), powerIntervalFromScaled (690897310472797041/500000000000000000:ℚ) (16038509421532,16049578658096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38461528515820,38702141454591), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819)⟩,⟨powerIntervalFromScaled (361355300705251129/200000000000000000:ℚ) (23729772478538,23759739353506), powerIntervalFromScaled (928749092642347041/500000000000000000:ℚ) (24709191516072,24741856640075)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38872296114929,39117402618822), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39034025948100,39280907270899)⟩,⟨powerIntervalFromScaled (1839343924002734709/1000000000000000000:ℚ) (24357203884676,24388892636032), powerIntervalFromScaled (1889611402151857179/1000000000000000000:ℚ) (25335711225771,25370132344560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34075697124844,34269658086953)⟩,⟨powerIntervalFromScaled (1344650034271634709/1000000000000000000:ℚ) (15412610763973,15422351412606), powerIntervalFromScaled (1388486483757257179/1000000000000000000:ℚ) (16152102269691,16163416502843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819), powerIntervalFromScaled (513504960503/274106368000:ℚ) (38803519597046,39047872302908)⟩,⟨powerIntervalFromScaled (1815346394916234709/1000000000000000000:ℚ) (23894375561472,23924791836002), powerIntervalFromScaled (1866307905352757179/1000000000000000000:ℚ) (24880573715739,24913716898670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39034025948100,39280907270899), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39196116450440,39444779696988)⟩,⟨powerIntervalFromScaled (1846965098106140689/1000000000000000000:ℚ) (24504774544191,24536871738621), powerIntervalFromScaled (948729068762936919/500000000000000000:ℚ) (25489549416909,25524405201426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34075697124844,34269658086953), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253)⟩,⟨powerIntervalFromScaled (1351132215780540689/1000000000000000000:ℚ) (15521270682266,15531239355146), powerIntervalFromScaled (697585885276186919/500000000000000000:ℚ) (16265835688652,16277396392976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (38803519597046,39047872302908), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114)⟩,⟨powerIntervalFromScaled (1823914463000740689/1000000000000000000:ℚ) (24059301991939,24090170214294), powerIntervalFromScaled (937558061369236919/500000000000000000:ℚ) (25052299801627,25085923736847)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39196116450440,39444779696988), powerIntervalFromScaled (775338830951/411159552000:ℚ) (39358567732678,39609020017057)⟩,⟨powerIntervalFromScaled (463644960058992251/250000000000000000:ℚ) (24652501182322,24685008555093), powerIntervalFromScaled (952649334289535337/500000000000000000:ℚ) (25643559073554,25678851370368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34377448229984,34574537956717)⟩,⟨powerIntervalFromScaled (339401901049417251/250000000000000000:ℚ) (15630056850834,15640254928142), powerIntervalFromScaled (700925231272535337/500000000000000000:ℚ) (16379707962890,16391516605374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39147137069605,39395261535449)⟩,⟨powerIntervalFromScaled (458120172995942251/250000000000000000:ℚ) (24224550327848,24255873040677), powerIntervalFromScaled (941961410209135337/500000000000000000:ℚ) (25224368304106,25258475679350)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (39358567732678,39609020017057), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39521379905363,39773628350881)⟩,⟨powerIntervalFromScaled (1862188132457888091/1000000000000000000:ℚ) (24800382119045,24833301397050), powerIntervalFromScaled (956566487987795037/500000000000000000:ℚ) (25797738469366,25833469116493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34377448229984,34574537956717), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520)⟩,⟨powerIntervalFromScaled (1364076182188488091/1000000000000000000:ℚ) (15738967605276,15749396459776), powerIntervalFromScaled (704261270519745037/500000000000000000:ℚ) (16493717384955,16505775424995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39147137069605,39395261535449), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681)⟩,⟨powerIntervalFromScaled (1841045066150588091/1000000000000000000:ℚ) (24390119133806,24421898874145), powerIntervalFromScaled (946363990727795037/500000000000000000:ℚ) (25396777760197,25431371257576)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39521379905363,39773628350881), powerIntervalFromScaled (259435086107/137053184000:ℚ) (39684553078867,39938604818047)⟩,⟨powerIntervalFromScaled (934894978461600549/500000000000000000:ℚ) (24948415681022,24981748582794), powerIntervalFromScaled (480240260118019357/250000000000000000:ℚ) (25952085884686,25988256711600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34680628499898,34880874287625)⟩,⟨powerIntervalFromScaled (685268966251200549/500000000000000000:ℚ) (15848001289235,15858662286278), powerIntervalFromScaled (353796996857469357/250000000000000000:ℚ) (16607862255396,16620171144807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39492381995980,39744310303333)⟩,⟨powerIntervalFromScaled (924803784933550549/500000000000000000:ℚ) (24556006981041,24588246280321), powerIntervalFromScaled (475382897250169357/250000000000000000:ℚ) (25569526713512,25604609009512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (39684553078867,39938604818047), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39848087363386,40103949537952)⟩,⟨powerIntervalFromScaled (1877385295868130963/1000000000000000000:ℚ) (25096600201552,25130348437266), powerIntervalFromScaled (964391421457894797/500000000000000000:ℚ) (26106599606462,26143212434101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34680628499898,34880874287625), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781)⟩,⟨powerIntervalFromScaled (1376992837971230963/1000000000000000000:ℚ) (15957156254294,15968050751830), powerIntervalFromScaled (710923391599344797/500000000000000000:ℚ) (16722140882660,16734702065680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39492381995980,39744310303333), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690)⟩,⟨powerIntervalFromScaled (1858168187579430963/1000000000000000000:ℚ) (24722212447347,24754913831391), powerIntervalFromScaled (955166813144794797/500000000000000000:ℚ) (25742613714178,25778187479666)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39848087363386,40103949537952), powerIntervalFromScaled (781271685691/411159552000:ℚ) (40011982868937,40269662629803)⟩,⟨powerIntervalFromScaled (1884974131613356569/1000000000000000000:ℚ) (25244934020507,25279099291993), powerIntervalFromScaled (24207479553054617/12500000000000000:ℚ) (26261277928201,26298334568973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34985238864432,35188668086527)⟩,⟨powerIntervalFromScaled (1383440881509356569/1000000000000000000:ℚ) (16066430859909,16077560208492), powerIntervalFromScaled (17856236373959617/12500000000000000:ℚ) (16836551583026,16849366496324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39839255435028,40095019753794)⟩,⟨powerIntervalFromScaled (1866726903813056569/1000000000000000000:ℚ) (24888734117006,24921900106034), powerIntervalFromScaled (23989175958043367/12500000000000000:ℚ) (25916037318776,25952105218997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (40011982868937,40269662629803), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40176239705365,40435744212620)⟩,⟨powerIntervalFromScaled (946278223281292527/500000000000000000:ℚ) (25393415484271,25427999485019), powerIntervalFromScaled (388881517096980997/200000000000000000:ℚ) (26416119149905,26453621407697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34985238864432,35188668086527), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190)⟩,⟨powerIntervalFromScaled (694941023056042527/500000000000000000:ℚ) (16175823473315,16187189016113), powerIntervalFromScaled (287028869848380997/200000000000000000:ℚ) (16951092680512,16964162753196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39839255435028,40095019753794), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446)⟩,⟨powerIntervalFromScaled (937641851585842527/500000000000000000:ℚ) (25055570580715,25089203689346), powerIntervalFromScaled (385586584693500997/200000000000000000:ℚ) (26089796090261,26126360784842)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40176239705365,40435744212620), powerIntervalFromScaled (784238113061/411159552000:ℚ) (40340857982337,40602194405237)⟩,⟨powerIntervalFromScaled (380026444640560147/200000000000000000:ℚ) (25542042945698,25577047360869), powerIntervalFromScaled (488052621938422973/250000000000000000:ℚ) (26571121578034,26609071248218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35291280250264,35497920356887)⟩,⟨powerIntervalFromScaled (279263262971080147/200000000000000000:ℚ) (16285332469446,16296935542247), powerIntervalFromScaled (360445770729672973/250000000000000000:ℚ) (17065762506807,17079089160428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40187758441999,40447391030209)⟩,⟨powerIntervalFromScaled (376767714067460147/200000000000000000:ℚ) (25222720435530,25256823172785), powerIntervalFromScaled (484182537562722973/250000000000000000:ℚ) (26263888597915,26300952740863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (40340857982337,40602194405237), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40505837809348,40769013326299)⟩,⟨powerIntervalFromScaled (953850722051268709/500000000000000000:ℚ) (25690814764037,25726241270470), powerIntervalFromScaled (980003526127176951/500000000000000000:ℚ) (26726283525422,26764682394864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35291280250264,35497920356887), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527)⟩,⟨powerIntervalFromScaled (701371835447618709/500000000000000000:ℚ) (16394956230859,16406798162082), powerIntervalFromScaled (724207546388576951/500000000000000000:ℚ) (17180559401179,17194144049741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40187758441999,40447391030209), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407)⟩,⟨powerIntervalFromScaled (946195745034368709/500000000000000000:ℚ) (25390182284790,25424757154095), powerIntervalFromScaled (972762870282576951/500000000000000000:ℚ) (26438313417260,26475879656968)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40505837809348,40769013326299), powerIntervalFromScaled (262401513477/137053184000:ℚ) (40671179295717,40936201094266)⟩,⟨powerIntervalFromScaled (1915264091912365629/1000000000000000000:ℚ) (25839729304900,25875579571122), powerIntervalFromScaled (983898630139121617/500000000000000000:ℚ) (26881603311249,26920453158314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527), powerIntervalFromScaled (148024725763/82231910400:ℚ) (35598753580937,35808632098810)⟩,⟨powerIntervalFromScaled (1409164097467265629/1000000000000000000:ℚ) (16504693147662,16516775258364), powerIntervalFromScaled (727520180366321617/500000000000000000:ℚ) (17295481710409,17309325760378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40537892068573,40801425272128)⟩,⟨powerIntervalFromScaled (1900942447202065629/1000000000000000000:ℚ) (25557954738072,25593004237257), powerIntervalFromScaled (977159839032221617/500000000000000000:ℚ) (26613069130019,26651140109263)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (40671179295717,40936201094266), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40836882550592,41103757827412)⟩,⟨powerIntervalFromScaled (192282014936268831/100000000000000000:ℚ) (25988784940180,26025060626414), powerIntervalFromScaled (1975581093202987277/1000000000000000000:ℚ) (27037079260973,27076381855534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (35598753580937,35808632098810), powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228)⟩,⟨powerIntervalFromScaled (141557757788468831/100000000000000000:ℚ) (16614541617413,16626865221299), powerIntervalFromScaled (1461658868784587277/1000000000000000000:ℚ) (17410527788710,17424632639017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40537892068573,40801425272128), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220)⟩,⟨powerIntervalFromScaled (190949142664828831/100000000000000000:ℚ) (25726036411093,25761563032399), powerIntervalFromScaled (1963111946483787277/1000000000000000000:ℚ) (26788154324027,26826732679968)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40836882550592,41103757827412), powerIntervalFromScaled (790170967801/411159552000:ℚ) (41002947682946,41271683643826)⟩,⟨powerIntervalFromScaled (241296199908100583/125000000000000000:ℚ) (26137980048032,26174682806204), powerIntervalFromScaled (396671706498404949/200000000000000000:ℚ) (27192709706281,27232466809727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35907659776875,36120804309067)⟩,⟨powerIntervalFromScaled (177748011942475583/125000000000000000:ℚ) (16724500045082,16737066448508), powerIntervalFromScaled (293654119803224949/200000000000000000:ℚ) (17525695997655,17540063039704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40889657362876,41157123615300)⟩,⟨powerIntervalFromScaled (239754801674300583/125000000000000000:ℚ) (25894425925682,25930432155763), powerIntervalFromScaled (394380505927884949/200000000000000000:ℚ) (26963567593192,27002655957382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (41002947682946,41271683643826), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41169374801581,41439978661415)⟩,⟨powerIntervalFromScaled (968956212254296541/500000000000000000:ℚ) (26287313012787,26324444486538), powerIntervalFromScaled (497782389923472689/250000000000000000:ℚ) (27348492985042,27388706350284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35907659776875,36120804309067), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405)⟩,⟨powerIntervalFromScaled (714191816950746541/500000000000000000:ℚ) (16834566842942,16847377344931), powerIntervalFromScaled (368718883398222689/250000000000000000:ℚ) (17640984706095,17655615323774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40889657362876,41157123615300), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746)⟩,⟨powerIntervalFromScaled (963291696250796541/500000000000000000:ℚ) (26063121909698,26099610229621), powerIntervalFromScaled (495172852856747689/250000000000000000:ℚ) (27139307537412,27178908535790)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41169374801581,41439978661415), powerIntervalFromScaled (793137395171/411159552000:ℚ) (41336164015129,41608642997900)⟩,⟨powerIntervalFromScaled (243181076007877989/125000000000000000:ℚ) (26436782224926,26474344049616), powerIntervalFromScaled (79955766257659141/40000000000000000:ℚ) (27504427441249,27545098812729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36217999755407,36434437981116)⟩,⟨powerIntervalFromScaled (179347022064402989/125000000000000000:ℚ) (16944740430512,16957796322758), powerIntervalFromScaled (59258946190523141/40000000000000000:ℚ) (17756392290101,17771287859787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41243055369514,41514487191703)⟩,⟨powerIntervalFromScaled (241890793638140489/125000000000000000:ℚ) (26232122996977,26269095882227), powerIntervalFromScaled (79579143032871141/40000000000000000:ℚ) (27315372762536,27355489015433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (41336164015129,41608642997900), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41503315432050,41777676770819)⟩,⟨powerIntervalFromScaled (1952978132974906231/1000000000000000000:ℚ) (26586386081013,26624379883735), powerIntervalFromScaled (1003326152225605837/500000000000000000:ℚ) (27660511424972,27701642538669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36217999755407,36434437981116), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870)⟩,⟨powerIntervalFromScaled (1441161707002706231/1000000000000000000:ℚ) (17055019234487,17068321801362), powerIntervalFromScaled (744032472428155837/500000000000000000:ℚ) (17871917132888,17887079023452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41243055369514,41514487191703), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085)⟩,⟨powerIntervalFromScaled (1943667268413406231/1000000000000000000:ℚ) (26401427827268,26438887747749), powerIntervalFromScaled (999132003438905837/500000000000000000:ℚ) (27491761880295,27532396002434)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41503315432050,41777676770819), powerIntervalFromScaled (265367940847/137053184000:ℚ) (41670829160632,41947080097529)⟩,⟨powerIntervalFromScaled (490125245592143769/250000000000000000:ℚ) (26736122983657,26774550383242), powerIntervalFromScaled (1007201992761283809/500000000000000000:ℚ) (27816743292310,27858335875747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36529774430794,36749534105132)⟩,⟨powerIntervalFromScaled (361885052265168769/250000000000000000:ℚ) (17165401688659,17178952207226), powerIntervalFromScaled (747324693141433809/500000000000000000:ℚ) (17987557624738,18002987197557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571)⟩,⟨powerIntervalFromScaled (488051533926918769/250000000000000000:ℚ) (26571035046176,26608984466217), powerIntervalFromScaled (1003523844363383809/500000000000000000:ℚ) (27668473508241,27709628108738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (41670829160632,41947080097529), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41838705308996,42116853095206)⟩,⟨powerIntervalFromScaled (393603427888930197/200000000000000000:ℚ) (26885991341447,26924853948472), powerIntervalFromScaled (1011074590768644091/500000000000000000:ℚ) (27973121405339,28015177177595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36529774430794,36749534105132), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164)⟩,⟨powerIntervalFromScaled (290782333292170197/200000000000000000:ℚ) (17275886233855,17289685973873), powerIntervalFromScaled (750613480766544091/500000000000000000:ℚ) (18103312162937,18119010771900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610)⟩,⟨powerIntervalFromScaled (392148587268190197/200000000000000000:ℚ) (26740943305104,26779384683457), powerIntervalFromScaled (1007914802788844091/500000000000000000:ℚ) (27845506269692,27887183952059)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41838705308996,42116853095206), powerIntervalFromScaled (799070249911/411159552000:ℚ) (42006943985094,42286995880842)⟩,⟨powerIntervalFromScaled (1975526587480314459/1000000000000000000:ℚ) (27035989568922,27075288985723), powerIntervalFromScaled (507471968614628939/250000000000000000:ℚ) (28129644132062,28172164803774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164), powerIntervalFromScaled (50132622553/27410636800:ℚ) (36842984714246,37066093668026)⟩,⟨powerIntervalFromScaled (1460276063048614459/1000000000000000000:ℚ) (17386471317860,17400521541795), powerIntervalFromScaled (376949413294228939/250000000000000000:ℚ) (18219179151713,18235148143227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420)⟩,⟨powerIntervalFromScaled (1969277655738014459/1000000000000000000:ℚ) (26911151261198,26950087051044), powerIntervalFromScaled (506152435429078939/250000000000000000:ℚ) (28022858793680,28065062155828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (42006943985094,42286995880842), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42175545296707,42457508571252)⟩,⟨powerIntervalFromScaled (61969665932124321/31250000000000000:ℚ) (27186116086510,27225853907186), powerIntervalFromScaled (254702505791337989/125000000000000000:ℚ) (28286309846372,28329297119747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (36842984714246,37066093668026), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575)⟩,⟨powerIntervalFromScaled (45832293210724321/31250000000000000:ℚ) (17497155395361,17511457358392), powerIntervalFromScaled (189295180482875489/125000000000000000:ℚ) (18335157002158,18351397715157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988)⟩,⟨powerIntervalFromScaled (15451642807767799/7812500000000000:ℚ) (27081657577287,27121090226239), powerIntervalFromScaled (254173510188037989/125000000000000000:ℚ) (28200529714889,28243261349125)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42175545296707,42457508571252), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42513836256770,42799644132747)⟩,⟨powerIntervalFromScaled (1981118105768627841/1000000000000000000:ℚ) (27147848757485,27187474713201), powerIntervalFromScaled (2062470964245902483/1000000000000000000:ℚ) (28791681779463,28836182843305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575), powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164)⟩,⟨powerIntervalFromScaled (1463576425390127841/1000000000000000000:ℚ) (17443904601339,17458085322806), powerIntervalFromScaled (1536874462087602483/1000000000000000000:ℚ) (18734705500667,18751890486254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208)⟩,⟨powerIntervalFromScaled (1976933608729027841/1000000000000000000:ℚ) (27064123526724,27103505008370), powerIntervalFromScaled (2060345518592002483/1000000000000000000:ℚ) (28748348099756,28792718849358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42513836256770,42799644132747), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (998001812838387231/500000000000000000:ℚ) (27446344959001,27486845580540), powerIntervalFromScaled (2077976604698856127/1000000000000000000:ℚ) (29108433567217,29153890068145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (738084694518887231/500000000000000000:ℚ) (17663596785485,17678279229005), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (996951050106387231/500000000000000000:ℚ) (27404141117257,27444517781542), powerIntervalFromScaled (2077976604698856127/1000000000000000000:ℚ) (29108433567217,29153890068145)⟩⟩])

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T2Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T2Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T2Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T2Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T2Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T2Pack4Fast.wy smallRowParametersB6T2Pack4Fast.wz smallRowParametersB6T2Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T3Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5547721273129/8000000000000:ℚ),(3844449273129/8000000000000:ℚ),(21849/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20157456407,20742336930), powerIntervalFromScaled (2414697937/12848736000:ℚ) (265818509997,270299470697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105142907336139511/200000000000000000:ℚ) (3903620338555,3908979056510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (232871063/1606092000:ℚ) (151397562009,154349572377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630), powerIntervalFromScaled (6508454567/25697472000:ℚ) (507907730523,514930893421)⟩,⟨powerIntervalFromScaled (94081393794512221/200000000000000000:ℚ) (3317731396192,3323073827831), powerIntervalFromScaled (14178609528009139/20000000000000000:ℚ) (6045589687553,6050028228645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (265818509997,270299470697), powerIntervalFromScaled (1595946611/5139494400:ℚ) (790410274209,799708288440)⟩,⟨powerIntervalFromScaled (88385845894132221/200000000000000000:ℚ) (3028057897098,3033337987679), powerIntervalFromScaled (13888627554663139/20000000000000000:ℚ) (5865561386811,5870126541269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (151397562009,154349572377), powerIntervalFromScaled (882523/3212184:ℚ) (605994372676,613874134889)⟩,⟨powerIntervalFromScaled (92102528965152221/200000000000000000:ℚ) (3216139472285,3221464413887), powerIntervalFromScaled (14117469450639139/20000000000000000:ℚ) (6007489221719,6011955218457)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (507907730523,514930893421), powerIntervalFromScaled (1077816421/3426329600:ℚ) (812910957358,822367277104)⟩,⟨powerIntervalFromScaled (63686060657804209/100000000000000000:ℚ) (5168020105504,5172997397938), powerIntervalFromScaled (753338641626759183/1000000000000000000:ℚ) (6607562561788,6611556618876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (790410274209,799708288440), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1168500030759,1180117824418)⟩,⟨powerIntervalFromScaled (60108555184664209/100000000000000000:ℚ) (4748888561383,4754048534943), powerIntervalFromScaled (725088387258159183/1000000000000000000:ℚ) (6248231760534,6252518448200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (605994372676,613874134889), powerIntervalFromScaled (1090913437/3212184000:ℚ) (959948716132,970371724799)⟩,⟨powerIntervalFromScaled (62206016180854209/100000000000000000:ℚ) (4993262765109,4998322491215), powerIntervalFromScaled (743529977411459183/1000000000000000000:ℚ) (6482080904880,6486180468354)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (812910957358,822367277104), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143)⟩,⟨powerIntervalFromScaled (340730774172628563/500000000000000000:ℚ) (5705988239336,5710658895954), powerIntervalFromScaled (159162830696635673/200000000000000000:ℚ) (7159639088265,7163128560716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1168500030759,1180117824418), powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351)⟩,⟨powerIntervalFromScaled (319088070262228563/500000000000000000:ℚ) (5183645202980,5188614701111), powerIntervalFromScaled (152051049228615673/200000000000000000:ℚ) (6696502706137,6700419874670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (959948716132,970371724799), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (330353523462628563/500000000000000000:ℚ) (5453555584220,5458379779752), powerIntervalFromScaled (156222075521155673/200000000000000000:ℚ) (6966942499292,6970615393180)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1418055735201,1430877808118)⟩,⟨powerIntervalFromScaled (732274513629388151/1000000000000000000:ℚ) (6339032167900,6343247686690), powerIntervalFromScaled (395114060190595103/500000000000000000:ℚ) (7086236869350,7089797113059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351), powerIntervalFromScaled (381364945/822319104:ℚ) (1887434317763,1901992689379)⟩,⟨powerIntervalFromScaled (685163025503288151/1000000000000000000:ℚ) (5751386906398,5756028201710), powerIntervalFromScaled (373566831238195103/500000000000000000:ℚ) (6528094130344,6532155412775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (561399637/1284873600:ℚ) (1658415835225,1672204233935)⟩,⟨powerIntervalFromScaled (708141871047688151/1000000000000000000:ℚ) (6035753739930,6040199402518), powerIntervalFromScaled (384786393214595103/500000000000000000:ℚ) (6816909473373,6820719812423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1418055735201,1430877808118), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468)⟩,⟨powerIntervalFromScaled (185195855408950783/250000000000000000:ℚ) (6447081073048,6451209436377), powerIntervalFromScaled (99792070772271823/125000000000000000:ℚ) (7192862734428,7196319812961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1887434317763,1901992689379), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2168605608056,2183934717428)⟩,⟨powerIntervalFromScaled (172450601409950783/250000000000000000:ℚ) (5808449475202,5813053125383), powerIntervalFromScaled (93924838490246823/125000000000000000:ℚ) (6582684749687,6586700002390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1658415835225,1672204233935), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1937237882381,1951946113856)⟩,⟨powerIntervalFromScaled (178250316499250783/250000000000000000:ℚ) (6096443474582,6100844825008), powerIntervalFromScaled (96787569521971823/125000000000000000:ℚ) (6878263625397,6882018333446)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892)⟩,⟨powerIntervalFromScaled (744786567250809201/1000000000000000000:ℚ) (6498113825998,6502200104618), powerIntervalFromScaled (801969427596964319/1000000000000000000:ℚ) (7240797959624,7244207906342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2168605608056,2183934717428), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2470932966863,2486902961287)⟩,⟨powerIntervalFromScaled (689894999411309201/1000000000000000000:ℚ) (5809590155948,5814193045247), powerIntervalFromScaled (751141781453464319/1000000000000000000:ℚ) (6579392138770,6583410186487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1937237882381,1951946113856), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2239549394559,2255045436935)⟩,⟨powerIntervalFromScaled (713080751846509201/1000000000000000000:ℚ) (6097437781838,6101838398924), powerIntervalFromScaled (774278554020964319/1000000000000000000:ℚ) (6877977691965,6881732661131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064)⟩,⟨powerIntervalFromScaled (372144156930399379/500000000000000000:ℚ) (6491755075194,6495846629570), powerIntervalFromScaled (160226335844391719/200000000000000000:ℚ) (7229735021231,7233155886617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2470932966863,2486902961287), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2794633921398,2811100835762)⟩,⟨powerIntervalFromScaled (342723657795499379/500000000000000000:ℚ) (5754878433540,5759517449049), powerIntervalFromScaled (149274083050251719/200000000000000000:ℚ) (6518340103666,6522409540616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2239549394559,2255045436935), powerIntervalFromScaled (429021187/803046000:ℚ) (2565618908931,2581753441240)⟩,⟨powerIntervalFromScaled (354191027521599379/500000000000000000:ℚ) (6038748918563,6043192415031), powerIntervalFromScaled (153901754496331719/200000000000000000:ℚ) (6816079933237,6819891018951)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552)⟩,⟨powerIntervalFromScaled (739295896763582913/1000000000000000000:ℚ) (6428150339001,6432294164339), powerIntervalFromScaled (795831751931279593/1000000000000000000:ℚ) (7159870715380,7163359962765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2794633921398,2811100835762), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3139915692833,3156722004874)⟩,⟨powerIntervalFromScaled (676468503131382913/1000000000000000000:ℚ) (5644929172489,5649638487784), powerIntervalFromScaled (737095305710079593/1000000000000000000:ℚ) (6400177219557,6404343743651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2565618908931,2581753441240), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2915700903621,2932308057127)⟩,⟨powerIntervalFromScaled (698909897906082913/1000000000000000000:ℚ) (5920985050389,5925512072160), powerIntervalFromScaled (759996806956779593/1000000000000000000:ℚ) (6693172691505,6697092769987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577)⟩,⟨powerIntervalFromScaled (364909767160690517/500000000000000000:ℚ) (6307965631546,6312205714791), powerIntervalFromScaled (98260210450927113/125000000000000000:ℚ) (7031906426417,7035518340424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3139915692833,3156722004874), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3506976215523,3523951351176)⟩,⟨powerIntervalFromScaled (331485249430740517/500000000000000000:ℚ) (5480909497509,5485717864317), powerIntervalFromScaled (90416314097689613/125000000000000000:ℚ) (6226083303610,6230387060466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2915700903621,2932308057127), powerIntervalFromScaled (384895037/642436800:ℚ) (3290037325690,3306935361054)⟩,⟨powerIntervalFromScaled (342336048936840517/500000000000000000:ℚ) (5745359125950,5750004349849), powerIntervalFromScaled (93218998962839613/125000000000000000:ℚ) (6510440257539,6514516283296)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528)⟩,⟨powerIntervalFromScaled (339431658072421109/500000000000000000:ℚ) (5674188974570,5678879883912), powerIntervalFromScaled (788113393907330903/1000000000000000000:ℚ) (7058511236020,7062097923974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3506976215523,3523951351176), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4307183925109,4323935052196)⟩,⟨powerIntervalFromScaled (301935662439021109/500000000000000000:ℚ) (4781121509857,4786269290421), powerIntervalFromScaled (721309773011930903/1000000000000000000:ℚ) (6200653630332,6204976843508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3290037325690,3306935361054), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (311669404134121109/500000000000000000:ℚ) (5008285270234,5013338256060), powerIntervalFromScaled (743003661995230903/1000000000000000000:ℚ) (6475369333553,6479474441075)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (67580847613628469/200000000000000000:ℚ) (2044760964626,2049499658391), powerIntervalFromScaled (385993442923112769/500000000000000000:ℚ) (6848216467799,6851998520264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4307183925109,4323935052196), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (348485803744662769/500000000000000000:ℚ) (5896977606532,5901521239181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (358225694804362769/500000000000000000:ℚ) (6139649070783,6144018337951)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12563227230475,12576506419480)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14003017742942,14024861822248)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12563227230475,12576506419480), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (754960922588930903/1000000000000000000:ℚ) (6628389565494,6632365773234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14003017742942,14024861822248), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242)⟩,⟨powerIntervalFromScaled (20284068735388151/1000000000000000000:ℚ) (33375714407,33654427277), powerIntervalFromScaled (936869888888430903/1000000000000000000:ℚ) (9090082752153,9091347501691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (57591969664288151/1000000000000000000:ℚ) (153622708822,154561081955), powerIntervalFromScaled (1031130733006230903/1000000000000000000:ℚ) (10458010927632,10458694942096)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21259838720034,21334204165064)⟩,⟨powerIntervalFromScaled (239656602514978563/500000000000000000:ℚ) (3410028449062,3415382832712), powerIntervalFromScaled (151029133145075673/200000000000000000:ℚ) (6630762631373,6634736799270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23157615519587,23247820117647)⟩,⟨powerIntervalFromScaled (329897305704778563/500000000000000000:ℚ) (5442541017244,5447371530093), powerIntervalFromScaled (189301452196735673/200000000000000000:ℚ) (9227206139933,9228288471633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24263489983829,24363263348420)⟩,⟨powerIntervalFromScaled (376643625245328563/500000000000000000:ℚ) (6606903136297,6610897756971), powerIntervalFromScaled (211610316812195673/200000000000000000:ℚ) (10859262144129,10860569566797)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21259838720034,21334204165064), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952)⟩,⟨powerIntervalFromScaled (58970120629184209/100000000000000000:ℚ) (4617885227166,4623091450971), powerIntervalFromScaled (887379259974259183/1000000000000000000:ℚ) (8396258284981,8398398873025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23157615519587,23247820117647), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25286291192784,25395124356588)⟩,⟨powerIntervalFromScaled (77947888624714209/100000000000000000:ℚ) (6945664155535,6949356831347), powerIntervalFromScaled (1088261850337859183/1000000000000000000:ℚ) (11315174121138,11317216159132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24263489983829,24363263348420), powerIntervalFromScaled (252516587/160609200:ℚ) (26575540285075,26696067852642)⟩,⟨powerIntervalFromScaled (89006633267134209/100000000000000000:ℚ) (8433479745506,8435575408316), powerIntervalFromScaled (1218356199943259183/1000000000000000000:ℚ) (13344478139472,13350102230866)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231)⟩,⟨powerIntervalFromScaled (699807620919582113/1000000000000000000:ℚ) (5932114598809,5936633871826), powerIntervalFromScaled (20393363059119139/20000000000000000:ℚ) (10288615688847,10289043231818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25286291192784,25395124356588), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27515804030064,27645045592554)⟩,⟨powerIntervalFromScaled (898944841489882113/1000000000000000000:ℚ) (8556835003934,8558780075743), powerIntervalFromScaled (24602755759765139/20000000000000000:ℚ) (13533405820180,13539387519634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26575540285075,26696067852642), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29000961413822,29144270801080)⟩,⟨powerIntervalFromScaled (1027869750718982113/1000000000000000000:ℚ) (10409731005049,10410341509912), powerIntervalFromScaled (27601206176817139/20000000000000000:ℚ) (16009111160194,16020117182179)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26535668529108,26655829978198)⟩,⟨powerIntervalFromScaled (431374528960112461/500000000000000000:ℚ) (8057519940854,8060058194771), powerIntervalFromScaled (1037776140225237637/1000000000000000000:ℚ) (10556616209720,10557451368957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27515804030064,27645045592554), powerIntervalFromScaled (55794477001/34263296000:ℚ) (28668573082920,28808702458308)⟩,⟨powerIntervalFromScaled (535653458477462461/500000000000000000:ℚ) (11058573797494,11060198995958), powerIntervalFromScaled (1253063388236237637/1000000000000000000:ℚ) (13903428502097,13910121723880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29000961413822,29144270801080), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30256416999395,30411896514260)⟩,⟨powerIntervalFromScaled (609911327665362461/500000000000000000:ℚ) (13367948302325,13373616606977), powerIntervalFromScaled (1413382793831437637/1000000000000000000:ℚ) (16576924042715,16589164827294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26535668529108,26655829978198), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515)⟩,⟨powerIntervalFromScaled (184017382245092221/200000000000000000:ℚ) (8852846848060,8854420055625), powerIntervalFromScaled (8810037232914621/8000000000000000:ℚ) (11513062720000,11515432046231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (28668573082920,28808702458308), powerIntervalFromScaled (21316721023/12848736000:ℚ) (29846787298990,29998268680817)⟩,⟨powerIntervalFromScaled (226675473321332221/200000000000000000:ℚ) (12006928522092,12010136177410), powerIntervalFromScaled (10571001865156221/8000000000000000:ℚ) (15024450166435,15033385466950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30256416999395,30411896514260), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31540489365014,31708668333172)⟩,⟨powerIntervalFromScaled (258432351650832221/200000000000000000:ℚ) (14541693513587,14549647722301), powerIntervalFromScaled (11939321587040221/8000000000000000:ℚ) (17948292909877,17963631471158)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28822532595453,28964132699169)⟩,⟨powerIntervalFromScaled (244329903711176307/250000000000000000:ℚ) (9669943509520,9670416817336), powerIntervalFromScaled (232934714580919511/200000000000000000:ℚ) (12494333065485,12498397232888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (29846787298990,29998268680817), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31050522708052,31213826523034)⟩,⟨powerIntervalFromScaled (298839299397176307/250000000000000000:ℚ) (12978094349754,12983036143572), powerIntervalFromScaled (277928591058219511/200000000000000000:ℚ) (16171758724897,16183115471910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31540489365014,31708668333172), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32853266756377,33034681762309)⟩,⟨powerIntervalFromScaled (341181851047776307/250000000000000000:ℚ) (15749945371449,15760397548681), powerIntervalFromScaled (314345695843719511/200000000000000000:ℚ) (19358605813772,19377290144960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28822532595453,28964132699169), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074)⟩,⟨powerIntervalFromScaled (1034437729807501519/1000000000000000000:ℚ) (10507044021076,10507803025572), powerIntervalFromScaled (61401101819181549/50000000000000000:ℚ) (13499416274817,13505333351559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31050522708052,31213826523034), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32279854168968,32455456995975)⟩,⟨powerIntervalFromScaled (1257236741067401519/1000000000000000000:ℚ) (13971125038545,13977950005825), powerIntervalFromScaled (72892772853686549/50000000000000000:ℚ) (17344385656702,17358340431593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32853266756377,33034681762309), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34194836017417,34390030807010)⟩,⟨powerIntervalFromScaled (1437511145899901519/1000000000000000000:ℚ) (16991946017598,17005107372386), powerIntervalFromScaled (82565641908861549/50000000000000000:ℚ) (20807099772677,20829377072531)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604)⟩,⟨powerIntervalFromScaled (545716131706546059/500000000000000000:ℚ) (11363361631729,11365482904158), powerIntervalFromScaled (20176401696779973/15625000000000000:ℚ) (14527359384808,14535284817449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32279854168968,32455456995975), powerIntervalFromScaled (179984779727/102789888000:ℚ) (33534855408486,33723239899970)⟩,⟨powerIntervalFromScaled (659503391148946059/500000000000000000:ℚ) (14985126240299,14993980764750), powerIntervalFromScaled (2980472994200231/1953125000000000:ℚ) (18541410952486,18558137541335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34194836017417,34390030807010), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35565282638173,35774808024389)⟩,⟨powerIntervalFromScaled (755252483571396059/500000000000000000:ℚ) (18266987471002,18283068340843), powerIntervalFromScaled (54098718296013071/31250000000000000:ℚ) (22293058315761,22319174968119)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31824367823496,31995387692966)⟩,⟨powerIntervalFromScaled (59027773744415249/50000000000000000:ℚ) (12744005158829,12748518917928), powerIntervalFromScaled (645943204789813263/500000000000000000:ℚ) (14537167047230,14545112166730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (33534855408486,33723239899970), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34172004934368,34366963129854)⟩,⟨powerIntervalFromScaled (70645968293945249/50000000000000000:ℚ) (16568984543915,16581207864757), powerIntervalFromScaled (764521976634213263/500000000000000000:ℚ) (18595425947228,18612280336599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35565282638173,35774808024389), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36261361315095,36478260737868)⟩,⟨powerIntervalFromScaled (80798104442380249/50000000000000000:ℚ) (20159622583198,20180274940146), powerIntervalFromScaled (870086857034913263/500000000000000000:ℚ) (22462845603552,22489410365143)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31824367823496,31995387692966), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755)⟩,⟨powerIntervalFromScaled (120960976618173411/100000000000000000:ℚ) (13204764773492,13210126925437), powerIntervalFromScaled (661391949905533191/500000000000000000:ℚ) (15047853991127,15056837437430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34172004934368,34366963129854), powerIntervalFromScaled (45783779227/25697472000:ℚ) (34815599058072,35017253863856)⟩,⟨powerIntervalFromScaled (144437347726893411/100000000000000000:ℚ) (17110572087231,17123999311985), powerIntervalFromScaled (781195095710583191/500000000000000000:ℚ) (19190815167066,19209093332997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36261361315095,36478260737868), powerIntervalFromScaled (367743343/200761500:ℚ) (36964690800186,37189104571631)⟩,⟨powerIntervalFromScaled (165330911534163411/100000000000000000:ℚ) (20843855370324,20866225807600), powerIntervalFromScaled (889787631099333191/500000000000000000:ℚ) (23209699697540,23238257711955)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33069911765237,33253534938071)⟩,⟨powerIntervalFromScaled (154828735454440439/125000000000000000:ℚ) (13670102244303,13676345096358), powerIntervalFromScaled (67682712386783587/50000000000000000:ℚ) (15563612180521,15573670009446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (34815599058072,35017253863856), powerIntervalFromScaled (369420570997/205579776000:ℚ) (35465646693141,35674121753646)⟩,⟨powerIntervalFromScaled (184474600453077939/125000000000000000:ℚ) (17657084355540,17671751868525), powerIntervalFromScaled (79785646464658587/50000000000000000:ℚ) (19791663795784,19811406210723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36964690800186,37189104571631), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37675281418752,37907350709112)⟩,⟨powerIntervalFromScaled (211338247229502939/125000000000000000:ℚ) (21536175897329,21560318196445), powerIntervalFromScaled (90951791241988587/50000000000000000:ℚ) (23965349388586,23995959948992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33069911765237,33253534938071), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125)⟩,⟨powerIntervalFromScaled (253522965693591129/200000000000000000:ℚ) (14139918333833,14147073878355), powerIntervalFromScaled (1384496347917756849/1000000000000000000:ℚ) (16084340179064,16095508121985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (35465646693141,35674121753646), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36122156688948,36337576382237)⟩,⟨powerIntervalFromScaled (301437664251671129/200000000000000000:ℚ) (18208424440436,18224368289668), powerIntervalFromScaled (1629011035228956849/1000000000000000000:ℚ) (20397872269694,20419119061118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37675281418752,37907350709112), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38393143419590,38633010251851)⟩,⟨powerIntervalFromScaled (345630358763891129/200000000000000000:ℚ) (22236510033553,22262477861113), powerIntervalFromScaled (1858554422190356849/1000000000000000000:ℚ) (24729719575495,24762441869580)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34341171507245,34537884434411)⟩,⟨powerIntervalFromScaled (1296563623102188091/1000000000000000000:ℚ) (14614116242272,14622216156911), powerIntervalFromScaled (1415309118503057179/1000000000000000000:ℚ) (16609938905169,16622252368968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36122156688948,36337576382237), powerIntervalFromScaled (22101249727/12092928000:ℚ) (36785137831697,37007627265048)⟩,⟨powerIntervalFromScaled (1538547028084888091/1000000000000000000:ℚ) (18764497533392,18781753431011), powerIntervalFromScaled (1662283401566757179/1000000000000000000:ℚ) (21009343079573,21032134030103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38393143419590,38633010251851), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39118286976211,39366094220812)⟩,⟨powerIntervalFromScaled (1765645701149088091/1000000000000000000:ℚ) (22944785625189,22972632532530), powerIntervalFromScaled (1898130097143157179/1000000000000000000:ℚ) (25502737087537,25537630196866)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34341171507245,34537884434411), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843)⟩,⟨powerIntervalFromScaled (662737655196692527/500000000000000000:ℚ) (15092601476422,15101677124403), powerIntervalFromScaled (361522875087919357/250000000000000000:ℚ) (17140311509888,17153805576999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (36785137831697,37007627265048), powerIntervalFromScaled (18943579127/10278988800:ℚ) (37454598845406,37684283850948)⟩,⟨powerIntervalFromScaled (784935971419292527/500000000000000000:ℚ) (19325210824798,19343814147545), powerIntervalFromScaled (423882235940544357/250000000000000000:ℚ) (21625980674716,21650355222298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39118286976211,39366094220812), powerIntervalFromScaled (243691357/128487360:ℚ) (39850722188047,40106613557658)⟩,⟨powerIntervalFromScaled (901593428644992527/500000000000000000:ℚ) (23660932394673,23690711817556), powerIntervalFromScaled (484440478608294357/250000000000000000:ℚ) (26284330588832,26321453488247)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35638219007041,35848514089873)⟩,⟨powerIntervalFromScaled (135434895289558831/100000000000000000:ℚ) (15575281728950,15585364159423), powerIntervalFromScaled (369210614054322973/250000000000000000:ℚ) (17675363264093,17690072692602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (37454598845406,37684283850948), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38130548392863,38367555523275)⟩,⟨powerIntervalFromScaled (160116210433158831/100000000000000000:ℚ) (19890473410159,19910459199897), powerIntervalFromScaled (432186649889372973/250000000000000000:ℚ) (22247691373631,22273688611759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39850722188047,40106613557658), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40590459081617,40854579125996)⟩,⟨powerIntervalFromScaled (184077443859568831/100000000000000000:ℚ) (24384881847284,24416647105622), powerIntervalFromScaled (494362239957397973/250000000000000000:ℚ) (27074430489378,27113842046458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35638219007041,35848514089873), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580)⟩,⟨powerIntervalFromScaled (1383183632166106231/1000000000000000000:ℚ) (16062066766891,16073186715340), powerIntervalFromScaled (301512193993484949/200000000000000000:ℚ) (18215001453995,18230960677815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38130548392863,38367555523275), powerIntervalFromScaled (192586128451/102789888000:ℚ) (38812995076554,39057451600826)⟩,⟨powerIntervalFromScaled (1632416570748306231/1000000000000000000:ℚ) (20460196202785,20481599167060), powerIntervalFromScaled (352387065638404949/200000000000000000:ℚ) (22874383280728,22902041958728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40590459081617,40854579125996), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41337507611674,41610001712600)⟩,⟨powerIntervalFromScaled (1878407639623706231/1000000000000000000:ℚ) (25116567184230,25150371481855), powerIntervalFromScaled (403438067873884949/200000000000000000:ℚ) (27872968862164,27914727836720)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580), powerIntervalFromScaled (749954395177/411159552000:ℚ) (36627970548004,36848778924463)⟩,⟨powerIntervalFromScaled (286115552033090197/200000000000000000:ℚ) (16872356405871,16885250958201), powerIntervalFromScaled (752286934107983809/500000000000000000:ℚ) (18162302077362,18178138207603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (38812995076554,39057451600826), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39156657516503,39404886686278)⟩,⟨powerIntervalFromScaled (336446746207370197/200000000000000000:ℚ) (21378706400967,21402442785700), powerIntervalFromScaled (880092322198733809/500000000000000000:ℚ) (22841188698111,22868758736317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41337507611674,41610001712600), powerIntervalFromScaled (9956044717/5139494400:ℚ) (41713776831898,41990512737901)⟩,⟨powerIntervalFromScaled (386936996909770197/200000000000000000:ℚ) (26223383261843,26260331049055), powerIntervalFromScaled (1009373624779883809/500000000000000000:ℚ) (27904401198037,27946253264284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (36627970548004,36848778924463), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36961125183148,37185500700725)⟩,⟨powerIntervalFromScaled (45160373941218071/31250000000000000:ℚ) (17123699716257,17137156437364), powerIntervalFromScaled (379934589111703939/250000000000000000:ℚ) (18430336306093,18446800814816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39156657516503,39404886686278), powerIntervalFromScaled (388322594083/205579776000:ℚ) (39501947439584,39753981338833)⟩,⟨powerIntervalFromScaled (26531260358888723/15625000000000000:ℚ) (21672050342264,21696544244891), powerIntervalFromScaled (444146605064403939/250000000000000000:ℚ) (23152776735792,23181181577050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (41713776831898,41990512737901), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42091877662322,42372892028593)⟩,⟨powerIntervalFromScaled (61053518578386821/31250000000000000:ℚ) (26600993320129,26639029367136), powerIntervalFromScaled (509619372308403939/250000000000000000:ℚ) (28303699860388,28346739005405)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36961125183148,37185500700725), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37295900359816,37523874524235)⟩,⟨powerIntervalFromScaled (1459676094412727841/1000000000000000000:ℚ) (17376037014970,17390063560296), powerIntervalFromScaled (1534894003394702483/1000000000000000000:ℚ) (18699448546239,18716549701610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (39501947439584,39753981338833), powerIntervalFromScaled (779795525347/411159552000:ℚ) (39848865904551,40104736705619)⟩,⟨powerIntervalFromScaled (1713758320056327841/1000000000000000000:ℚ) (21966478559732,21991738626467), powerIntervalFromScaled (1792980221533102483/1000000000000000000:ℚ) (23465540789376,23494789759958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42091877662322,42372892028593), powerIntervalFromScaled (50197004459/25697472000:ℚ) (42471811327598,42757140911938)⟩,⟨powerIntervalFromScaled (1972751342330127841/1000000000000000000:ℚ) (26980524489769,27019662244344), powerIntervalFromScaled (2058220642165002483/1000000000000000000:ℚ) (28705046612711,28749287240460)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37295900359816,37523874524235), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (737105017990687231/500000000000000000:ℚ) (17629357688685,17643961674291), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (39848865904551,40104736705619), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40197413966557,40457153929907)⟩,⟨powerIntervalFromScaled (864753295227437231/500000000000000000:ℚ) (22261980494750,22288015329903), powerIntervalFromScaled (1809365926628356127/1000000000000000000:ℚ) (23779470035572,23809572419199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (42471811327598,42757140911938), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (995900566379787231/500000000000000000:ℚ) (27361968967163,27402221862371), powerIntervalFromScaled (2077976604698856127/1000000000000000000:ℚ) (29108433567217,29153890068145)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T3Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T3Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20157456407,20742336930), powerIntervalFromScaled (1851033307/6424368000:ℚ) (671888018177,680300919767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104324911469399511/200000000000000000:ℚ) (3859270901186,3864633133933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (739617643/2141456000:ℚ) (995650444459,1006291746999)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341)⟩,⟨powerIntervalFromScaled (70534993316112221/200000000000000000:ℚ) (2176836712510,2181682338244), powerIntervalFromScaled (12603710734091139/20000000000000000:ℚ) (5088968262766,5093983928998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (671888018177,680300919767), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1395817617307,1408541208037)⟩,⟨powerIntervalFromScaled (76209187502192221/200000000000000000:ℚ) (2437728650640,2442751754318), powerIntervalFromScaled (13076488538303139/20000000000000000:ℚ) (5370645479992,5375516426803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (995650444459,1006291746999), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1861475805109,1875953668806)⟩,⟨powerIntervalFromScaled (66860938286812221/200000000000000000:ℚ) (2012973510220,2017684638408), powerIntervalFromScaled (12428963685739139/20000000000000000:ℚ) (4986077845661,4991140772211)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336)⟩,⟨powerIntervalFromScaled (50158917525484209/100000000000000000:ℚ) (3644353105738,3649721684108), powerIntervalFromScaled (636290433041759183/1000000000000000000:ℚ) (5161252575839,5166233222777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1395817617307,1408541208037), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1865549453776,1880040061621)⟩,⟨powerIntervalFromScaled (53109332812634209/100000000000000000:ℚ) (3962188434903,3967541386722), powerIntervalFromScaled (664547652948359183/1000000000000000000:ℚ) (5499995055986,5504792260765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1861475805109,1875953668806), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2404747175767,2420592247312)⟩,⟨powerIntervalFromScaled (47703810955724209/100000000000000000:ℚ) (3386375041305,3391726713176), powerIntervalFromScaled (617981834168159183/1000000000000000000:ℚ) (4945443037233,4950523779437)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2425136080661,2441020521183)⟩,⟨powerIntervalFromScaled (279080172520628563/500000000000000000:ℚ) (4261061130391,4266365382949), powerIntervalFromScaled (25035813995267971/40000000000000000:ℚ) (5038364236533,5043403529339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1865549453776,1880040061621), powerIntervalFromScaled (25190762251/51394944000:ℚ) (2128121301381,2143350367162)⟩,⟨powerIntervalFromScaled (293963680221678563/500000000000000000:ℚ) (4597577671347,4602790583461), powerIntervalFromScaled (26212712201463971/40000000000000000:ℚ) (5388600997414,5393461976757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2404747175767,2420592247312), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2704657345965,2721004413624)⟩,⟨powerIntervalFromScaled (265080977898578563/500000000000000000:ℚ) (3952027245389,3957381288632), powerIntervalFromScaled (24055921313499971/40000000000000000:ℚ) (4752500703909,4757659326905)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2425136080661,2441020521183), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204)⟩,⟨powerIntervalFromScaled (567709319682247921/1000000000000000000:ℚ) (4368129238727,4373408492714), powerIntervalFromScaled (126918328230575673/200000000000000000:ℚ) (5141105843521,5146096400083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25190762251/51394944000:ℚ) (2128121301381,2143350367162), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (597531381353247921/1000000000000000000:ℚ) (4707865146733,4713040176973), powerIntervalFromScaled (132858623816175673/200000000000000000:ℚ) (5496913453833,5501712467405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2704657345965,2721004413624), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (536022575133547921/1000000000000000000:ℚ) (4016103323542,4021449850938), powerIntervalFromScaled (121327902924495673/200000000000000000:ℚ) (4813219273973,4818354597883)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397)⟩,⟨powerIntervalFromScaled (573097289701488151/1000000000000000000:ℚ) (4428911858155,4434175211653), powerIntervalFromScaled (319568941379995103/500000000000000000:ℚ) (5195077622698,5200041374466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2709639602911,2725993663907)⟩,⟨powerIntervalFromScaled (602762928050488151/1000000000000000000:ℚ) (4768288475528,4773441148612), powerIntervalFromScaled (334455152359545103/500000000000000000:ℚ) (5552897866941,5557663628386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3361902417174,3378833091356)⟩,⟨powerIntervalFromScaled (537478985305588151/1000000000000000000:ℚ) (4032077253034,4037421673689), powerIntervalFromScaled (303743671080245103/500000000000000000:ℚ) (4823063605801,4828195046653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245)⟩,⟨powerIntervalFromScaled (143583853214525783/250000000000000000:ℚ) (4442916851616,4448176368459), powerIntervalFromScaled (79943348790596823/125000000000000000:ℚ) (5199940801793,5204902098023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2709639602911,2725993663907), powerIntervalFromScaled (14820201653/25697472000:ℚ) (3028944068274,3045661382636)⟩,⟨powerIntervalFromScaled (150907434779750783/250000000000000000:ℚ) (4778323496317,4783472347892), powerIntervalFromScaled (83647272425896823/125000000000000000:ℚ) (5556151413781,5560915217398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3361902417174,3378833091356), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3719565473592,3736556093916)⟩,⟨powerIntervalFromScaled (133635066997750783/250000000000000000:ℚ) (3999865975655,4005214549584), powerIntervalFromScaled (75493987247609323/125000000000000000:ℚ) (4782054811880,4787202234666)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876)⟩,⟨powerIntervalFromScaled (571436649952409201/1000000000000000000:ℚ) (4410149566217,4415417958403), powerIntervalFromScaled (635833207154264319/1000000000000000000:ℚ) (5155827677460,5160811004053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (3028944068274,3045661382636), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3367504409928,3384437328820)⟩,⟨powerIntervalFromScaled (600141562658009201/1000000000000000000:ℚ) (4737981742871,4743145770124), powerIntervalFromScaled (665107935431664319/1000000000000000000:ℚ) (5506780234591,5511573447841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3719565473592,3736556093916), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4096796852068,4113678998357)⟩,⟨powerIntervalFromScaled (527217395704309201/1000000000000000000:ℚ) (3919956736618,3925313974263), powerIntervalFromScaled (596045794899864319/1000000000000000000:ℚ) (4690751426299,4695932583946)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513)⟩,⟨powerIntervalFromScaled (282207944357949379/500000000000000000:ℚ) (4331106619170,4336394954913), powerIntervalFromScaled (125602852870291719/200000000000000000:ℚ) (5063337459468,5068365184628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3367504409928,3384437328820), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3725481186438,3742471421632)⟩,⟨powerIntervalFromScaled (296155128501999379/500000000000000000:ℚ) (4647805887755,4653002020110), powerIntervalFromScaled (131342654188951719/200000000000000000:ℚ) (5405396405607,5410247982541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4096796852068,4113678998357), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4493745241104,4510340511886)⟩,⟨powerIntervalFromScaled (257761673989299379/500000000000000000:ℚ) (3793411685671,3798777764046), powerIntervalFromScaled (116756805346151719/200000000000000000:ℚ) (4550253971224,4555481961001)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794)⟩,⟨powerIntervalFromScaled (553290107239382913/1000000000000000000:ℚ) (4206778256258,4212093690554), powerIntervalFromScaled (616109594408779593/1000000000000000000:ℚ) (4923539238087,4928629382018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3725481186438,3742471421632), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4103028722055,4119907690276)⟩,⟨powerIntervalFromScaled (580149934591182913/1000000000000000000:ℚ) (4508874424281,4514115010117), powerIntervalFromScaled (644010579206079593/1000000000000000000:ℚ) (5253122632418,5258056644529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4493745241104,4510340511886), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4910554046565,4926674355375)⟩,⟨powerIntervalFromScaled (499473268081282913/1000000000000000000:ℚ) (3621884422214,3627252615070), powerIntervalFromScaled (567184173739479593/1000000000000000000:ℚ) (4362219207411,4367499941933)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605)⟩,⟨powerIntervalFromScaled (269039293409290517/500000000000000000:ℚ) (4038659520433,4044003046111), powerIntervalFromScaled (75017701632902113/125000000000000000:ℚ) (4737982325039,4743146352076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4103028722055,4119907690276), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4500295616856,4516884758477)⟩,⟨powerIntervalFromScaled (281838579065690517/500000000000000000:ℚ) (4322815991239,4328106297606), powerIntervalFromScaled (78377401232414613/125000000000000000:ℚ) (5051605023289,5056638205352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4910554046565,4926674355375), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5347361788685,5362809640064)⟩,⟨powerIntervalFromScaled (239542334986340517/500000000000000000:ℚ) (3407650093234,3413004215062), powerIntervalFromScaled (68283334676039613/125000000000000000:ℚ) (4128885269381,4134214961263)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017)⟩,⟨powerIntervalFromScaled (238440006247971109/500000000000000000:ℚ) (3384733295983,3390084770710), powerIntervalFromScaled (596351900777730903/1000000000000000000:ℚ) (4694276104012,4699456007113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4500295616856,4516884758477), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925)⟩,⟨powerIntervalFromScaled (249632851802571109/500000000000000000:ℚ) (3619682677743,3625050821906), powerIntervalFromScaled (621977832878630903/1000000000000000000:ℚ) (4992295992075,4997356149697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5347361788685,5362809640064), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733)⟩,⟨powerIntervalFromScaled (203383420012171109/500000000000000000:ℚ) (2682174295201,2687326567132), powerIntervalFromScaled (537271215695730903/1000000000000000000:ℚ) (4029797205792,4035141932809)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (284903794728612769/500000000000000000:ℚ) (4391768574721,4397041790347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (296117204935912769/500000000000000000:ℚ) (4646935208192,4652131638180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249769709313912769/500000000000000000:ℚ) (3622586204529,3627954412495)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3504141840807/10000000000000:ℚ) (2156452324882,2161282228517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3890271260347/10000000000000:ℚ) (2512787467813,2517853880714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16725660735960,16765536873412)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1372159218353/2500000000000:ℚ) (4157633579134,4162958256239)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807), powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757)⟩,⟨powerIntervalFromScaled (212205603267082913/1000000000000000000:ℚ) (1035309507855,1038739259882), powerIntervalFromScaled (600228089339930903/1000000000000000000:ℚ) (4738981138747,4744144796081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18426406446539,18478620162392)⟩,⟨powerIntervalFromScaled (250569166904282913/1000000000000000000:ℚ) (1320241509535,1324145634366), powerIntervalFromScaled (664489410803430903/1000000000000000000:ℚ) (5499289879127,5504087498043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16725660735960,16765536873412), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20186628979194,20252383069413)⟩,⟨powerIntervalFromScaled (409326777214782913/1000000000000000000:ℚ) (2706904949442,2712068426905), powerIntervalFromScaled (841865701505530903/1000000000000000000:ℚ) (7773793660399,7776649066571)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19420245181725,19480012047749)⟩,⟨powerIntervalFromScaled (462056324135409201/1000000000000000000:ℚ) (3231923592726,3237251555164), powerIntervalFromScaled (137216983342491719/200000000000000000:ℚ) (5762711611007,5767345500588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18426406446539,18478620162392), powerIntervalFromScaled (11861731081/8565824000:ℚ) (20201261124539,20267130862986)⟩,⟨powerIntervalFromScaled (525845940193909201/1000000000000000000:ℚ) (3905047861247,3910406453817), powerIntervalFromScaled (152959359647231719/200000000000000000:ℚ) (6755106501700,6758972065259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20186628979194,20252383069413), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22048706479003,22129563754136)⟩,⟨powerIntervalFromScaled (701868193459409201/1000000000000000000:ℚ) (5957685607497,5962186961965), powerIntervalFromScaled (190208017470231719/200000000000000000:ℚ) (9291924790569,9292919992207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19420245181725,19480012047749), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242)⟩,⟨powerIntervalFromScaled (562006812613688151/1000000000000000000:ℚ) (4304088577904,4309383250248), powerIntervalFromScaled (100625579252809323/125000000000000000:ℚ) (7280924363205,7284294500433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11861731081/8565824000:ℚ) (20201261124539,20267130862986), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (640108406895088151/1000000000000000000:ℚ) (5206622511119,5211580422781), powerIntervalFromScaled (112408184767534323/125000000000000000:ℚ) (8561300425458,8563239997115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22048706479003,22129563754136), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927)⟩,⟨powerIntervalFromScaled (824852942341488151/1000000000000000000:ℚ) (7545047139989,7548147281829), powerIntervalFromScaled (136804694886371823/125000000000000000:ℚ) (11409099096950,11411295851755)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22012640610708,22093198178503)⟩,⟨powerIntervalFromScaled (697591376452647921/1000000000000000000:ℚ) (5904650636941,5909188976039), powerIntervalFromScaled (166209013413855673/200000000000000000:ℚ) (7628053519929,7631066005358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (25206675847/17131648000:ℚ) (23028597941549,23117702035419)⟩,⟨powerIntervalFromScaled (791084015533747921/1000000000000000000:ℚ) (7097468063473,7101017550044), powerIntervalFromScaled (186699090552175673/200000000000000000:ℚ) (9042224082793,9043551792722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927), powerIntervalFromScaled (4621328501/3023232000:ℚ) (25007944020088,25114292158702)⟩,⟨powerIntervalFromScaled (984608030946047921/1000000000000000000:ℚ) (9775625719406,9775949235888), powerIntervalFromScaled (226630893017835673/200000000000000000:ℚ) (12003479068856,12006680764273)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22012640610708,22093198178503), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186)⟩,⟨powerIntervalFromScaled (374073229115178563/500000000000000000:ℚ) (6541044421431,6545094844409), powerIntervalFromScaled (35474781669311971/40000000000000000:ℚ) (8389203524595,8391352600470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25206675847/17131648000:ℚ) (23028597941549,23117702035419), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24015345212025,24112950589736)⟩,⟨powerIntervalFromScaled (424871095657228563/500000000000000000:ℚ) (7880427298070,7883165248290), powerIntervalFromScaled (39911512375511971/40000000000000000:ℚ) (9967653049994,9967700145974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (25007944020088,25114292158702), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26038933219370,26154557046489)⟩,⟨powerIntervalFromScaled (523838399584178563/500000000000000000:ℚ) (10704063460276,10705127140153), powerIntervalFromScaled (48077938202523971/40000000000000000:ℚ) (13082766685433,13087901879320)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726)⟩,⟨powerIntervalFromScaled (199532887169595279/250000000000000000:ℚ) (7190160554920,7193620276514), powerIntervalFromScaled (942169103351659183/1000000000000000000:ℚ) (9165401149744,9166566071821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24015345212025,24112950589736), powerIntervalFromScaled (78586454911/51394944000:ℚ) (25024359443668,25130853735765)⟩,⟨powerIntervalFromScaled (227025900058020279/250000000000000000:ℚ) (8684676324213,8686462595729), powerIntervalFromScaled (1061834788255559183/1000000000000000000:ℚ) (10916031009680,10917428401953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26038933219370,26154557046489), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27092323223697,27217621237770)⟩,⟨powerIntervalFromScaled (277615600241645279/250000000000000000:ℚ) (11653956116484,11656561504117), powerIntervalFromScaled (1270511538456059183/1000000000000000000:ℚ) (14187145583332,14194394150604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456)⟩,⟨powerIntervalFromScaled (84753057992794209/100000000000000000:ℚ) (7850439617140,7853210812181), powerIntervalFromScaled (249231350713857789/250000000000000000:ℚ) (9955051813128,9955117214702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (25024359443668,25130853735765), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26055708627601,26171484978622)⟩,⟨powerIntervalFromScaled (96615327865524209/100000000000000000:ℚ) (9508738382713,9509436932723), powerIntervalFromScaled (281404803043007789/250000000000000000:ℚ) (11887053425371,11890054815916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27092323223697,27217621237770), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28168179937475,28303556008164)⟩,⟨powerIntervalFromScaled (117294965665814209/100000000000000000:ℚ) (12624243146074,12628540344467), powerIntervalFromScaled (334706578781557789/250000000000000000:ℚ) (15315194169592,15324731341142)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25258625794848,25367211324632)⟩,⟨powerIntervalFromScaled (183871016675767669/200000000000000000:ℚ) (8842547342405,8844133733608), powerIntervalFromScaled (20047087223921139/20000000000000000:ℚ) (10034411852446,10034462195771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26055708627601,26171484978622), powerIntervalFromScaled (161622550877/102789888000:ℚ) (26579779780422,26700346293184)⟩,⟨powerIntervalFromScaled (209380768138267669/200000000000000000:ℚ) (10692528842788,10693574538128), powerIntervalFromScaled (22713357161025139/20000000000000000:ℚ) (12042392520845,12045661534198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28168179937475,28303556008164), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28714553631290,28855121841072)⟩,⟨powerIntervalFromScaled (251630194335747669/200000000000000000:ℚ) (13985968744875,13992822664013), powerIntervalFromScaled (27022908256801139/20000000000000000:ℚ) (15521492148288,15531461287057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25258625794848,25367211324632), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962)⟩,⟨powerIntervalFromScaled (472084408134684777/500000000000000000:ℚ) (9193874386722,9195001334998), powerIntervalFromScaled (514367888322029763/500000000000000000:ℚ) (10422545931972,10423175916601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161622550877/102789888000:ℚ) (26579779780422,26700346293184), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27109459685316,27234916680709)⟩,⟨powerIntervalFromScaled (538142107413384777/500000000000000000:ℚ) (11133708860037,11135455220290), powerIntervalFromScaled (583369783659379763/500000000000000000:ℚ) (12526723363577,12530845448127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28714553631290,28855121841072), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29266568265459,29412431564940)⟩,⟨powerIntervalFromScaled (644880799956784777/500000000000000000:ℚ) (14502252183752,14510127263030), powerIntervalFromScaled (692245527870929763/500000000000000000:ℚ) (16084250364896,16095418114196)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26230190952701,26347556702384)⟩,⟨powerIntervalFromScaled (968829308260585147/1000000000000000000:ℚ) (9547293260759,9547938299963), powerIntervalFromScaled (527485105084773427/500000000000000000:ℚ) (10813093648554,10814328221494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27109459685316,27234916680709), powerIntervalFromScaled (54862992749/34263296000:ℚ) (27644756546275,27775205014258)⟩,⟨powerIntervalFromScaled (1105580597612885147/1000000000000000000:ℚ) (11579189308275,11581669114793), powerIntervalFromScaled (598867520678473427/500000000000000000:ℚ) (13015825062815,13020836428731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29266568265459,29412431564940), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29824231802235,29975493794436)⟩,⟨powerIntervalFromScaled (1321291455627185147/1000000000000000000:ℚ) (15023058634764,15031991074333), powerIntervalFromScaled (708881959687373427/500000000000000000:ℚ) (16652041222739,16664447510284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26230190952701,26347556702384), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866)⟩,⟨powerIntervalFromScaled (993334817481582113/1000000000000000000:ℚ) (9902641471890,9902782759502), powerIntervalFromScaled (1081055742901670927/1000000000000000000:ℚ) (11205888208407,11207751662687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54862992749/34263296000:ℚ) (27644756546275,27775205014258), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28185678504864,28321220100167)⟩,⟨powerIntervalFromScaled (1134791376838982113/1000000000000000000:ℚ) (12028817942870,12032063452095), powerIntervalFromScaled (1228652500431770927/1000000000000000000:ℚ) (13509541858121,13515478173074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29824231802235,29975493794436), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30387552145379,30544317081699)⟩,⟨powerIntervalFromScaled (1352738902434982113/1000000000000000000:ℚ) (15548240567065,15558266009356), powerIntervalFromScaled (1450962198584970927/1000000000000000000:ℚ) (17224713055790,17238397234810)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265)⟩,⟨powerIntervalFromScaled (25442091102095847/25000000000000000:ℚ) (10259377141203,10259760826752), powerIntervalFromScaled (1106990502731937637/1000000000000000000:ℚ) (11600766987191,11603282964083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28185678504864,28321220100167), powerIntervalFromScaled (167555405617/102789888000:ℚ) (28732233641244,28872970679148)⟩,⟨powerIntervalFromScaled (29097874528123347/25000000000000000:ℚ) (12482446638467,12486489582527), powerIntervalFromScaled (1259490210320237637/1000000000000000000:ℚ) (14007721976284,14014618365580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30387552145379,30544317081699), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30956537141099,31118909917329)⟩,⟨powerIntervalFromScaled (34602558629410847/25000000000000000:ℚ) (16077653942670,16088807473426), powerIntervalFromScaled (1484084134138337637/1000000000000000000:ℚ) (17802117618102,17817118467804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152)⟩,⟨powerIntervalFromScaled (520937064185512461/500000000000000000:ℚ) (10617567930038,10618497192240), powerIntervalFromScaled (283193165550358163/250000000000000000:ℚ) (11997571306159,12000762797623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (28732233641244,28872970679148), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29284429975184,29430465427358)⟩,⟨powerIntervalFromScaled (596474939036462461/500000000000000000:ℚ) (12939931144280,12944802731793), powerIntervalFromScaled (322561620055508163/250000000000000000:ℚ) (14510217402402,14518108449319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30956537141099,31118909917329), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31531194578954,31699280731354)⟩,⟨powerIntervalFromScaled (707690114029212461/500000000000000000:ℚ) (16611158033010,16623474182449), powerIntervalFromScaled (379282002655408163/250000000000000000:ℚ) (18384109909094,18400465635285)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27977913981904,28111493551299)⟩,⟨powerIntervalFromScaled (1079124050717898477/1000000000000000000:ℚ) (11176649596757,11178465536065), powerIntervalFromScaled (9061581761541821/8000000000000000:ℚ) (11996411811325,11999601300596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29284429975184,29430465427358), powerIntervalFromScaled (339560452289/205579776000:ℚ) (29562646081144,29711369558826)⟩,⟨powerIntervalFromScaled (1235113974209498477/1000000000000000000:ℚ) (13613454433530,13619588818555), powerIntervalFromScaled (10341482567563421/8000000000000000:ℚ) (14550301604874,14558273104456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31531194578954,31699280731354), powerIntervalFromScaled (117110226731/68526592000:ℚ) (31820652882651,31991635498319)⟩,⟨powerIntervalFromScaled (1459790434586498477/1000000000000000000:ℚ) (17378025399851,17392056456720), powerIntervalFromScaled (12165695319157821/8000000000000000:ℚ) (18447586345267,18464091491251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27977913981904,28111493551299), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629)⟩,⟨powerIntervalFromScaled (1091242973211763117/1000000000000000000:ℚ) (11360482773052,11362599303382), powerIntervalFromScaled (1145326990538773867/1000000000000000000:ℚ) (12192308549927,12195838623317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339560452289/205579776000:ℚ) (29562646081144,29711369558826), powerIntervalFromScaled (170521832987/102789888000:ℚ) (29842275467037,29993712957436)⟩,⟨powerIntervalFromScaled (1249716183135763117/1000000000000000000:ℚ) (13849208041071,13855796091149), powerIntervalFromScaled (1307846214819473867/1000000000000000000:ℚ) (14800263088097,14808739911741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (31820652882651,31991635498319), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32111532192749,32285437894176)⟩,⟨powerIntervalFromScaled (1475516863286463117/1000000000000000000:ℚ) (17652191769690,17666848068141), powerIntervalFromScaled (1537018708493473867/1000000000000000000:ℚ) (18737274253970,18754465351062)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28488396523928,28626809636491)⟩,⟨powerIntervalFromScaled (551660795774869049/500000000000000000:ℚ) (11544643124324,11547065144060), powerIntervalFromScaled (1157916924084421829/1000000000000000000:ℚ) (12388588462477,12392464404682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (29842275467037,29993712957436), powerIntervalFromScaled (114175626553/68526592000:ℚ) (30123319118782,30277496690009)⟩,⟨powerIntervalFromScaled (632147787493119049/500000000000000000:ℚ) (14085863155117,14092912511366), powerIntervalFromScaled (1322985629436221829/1000000000000000000:ℚ) (15051206501562,15060196848933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32111532192749,32285437894176), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32403833467404,32580688956060)⟩,⟨powerIntervalFromScaled (745610623778719049/500000000000000000:ℚ) (17927320932607,17942610934517), powerIntervalFromScaled (1553304856041321829/1000000000000000000:ℚ) (19028012500699,19045898628353)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28488396523928,28626809636491), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118)⟩,⟨powerIntervalFromScaled (223071942141492221/200000000000000000:ℚ) (11729112757663,11731845088401), powerIntervalFromScaled (1170467309239529757/1000000000000000000:ℚ) (12585233127145,12589460143478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114175626553/68526592000:ℚ) (30123319118782,30277496690009), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30405778018700,30562721819524)⟩,⟨powerIntervalFromScaled (255770394038572221/200000000000000000:ℚ) (14323402987832,14330921225803), powerIntervalFromScaled (1338103369880129757/1000000000000000000:ℚ) (15303114664027,15312626667815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32403833467404,32580688956060), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32697557661395,32877389717493)⟩,⟨powerIntervalFromScaled (301380681011012221/200000000000000000:ℚ) (18203396355479,18219328453281), powerIntervalFromScaled (1569570159677029757/1000000000000000000:ℚ) (19319784131119,19338374297952)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29003839338774,29147176337645)⟩,⟨powerIntervalFromScaled (1127357137817735889/1000000000000000000:ℚ) (11913873987108,11916921373879), powerIntervalFromScaled (236595587350439511/200000000000000000:ℚ) (12782224326779,12786807543363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30405778018700,30562721819524), powerIntervalFromScaled (345493307029/205579776000:ℚ) (30689653145547,30849389405147)⟩,⟨powerIntervalFromScaled (1293385191276435889/1000000000000000000:ℚ) (14561810945911,14569805575674), powerIntervalFromScaled (270639848700479511/200000000000000000:ℚ) (15555970586228,15566012312209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32697557661395,32877389717493), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32992705726147,33175541208413)⟩,⟨powerIntervalFromScaled (1522563155545935889/1000000000000000000:ℚ) (18480401675857,18496984192640), powerIntervalFromScaled (317162884765799511/200000000000000000:ℚ) (19612572360014,19631875503874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29003839338774,29147176337645), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138)⟩,⟨powerIntervalFromScaled (1139313682126396977/1000000000000000000:ℚ) (12098909328715,12102276440206), powerIntervalFromScaled (37357768739407297/31250000000000000:ℚ) (12979544044111,12984488508076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345493307029/205579776000:ℚ) (30689653145547,30849389405147), powerIntervalFromScaled (57829420119/34263296000:ℚ) (30974945474541,31137500502258)⟩,⟨powerIntervalFromScaled (1307895062803696977/1000000000000000000:ℚ) (14801070625539,14809549091776), powerIntervalFromScaled (42758533121032297/31250000000000000:ℚ) (15809757465970,15820336913068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32992705726147,33175541208413), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33289278609761,33475144455200)⟩,⟨powerIntervalFromScaled (1538200320863696977/1000000000000000000:ℚ) (18758320697998,18775561887606), powerIntervalFromScaled (50063670473976047/31250000000000000:ℚ) (19906360567403,19926385555445)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29524249019358,29672600787611)⟩,⟨powerIntervalFromScaled (1151229154948212689/1000000000000000000:ℚ) (12284201495786,12287892924568), powerIntervalFromScaled (603939546623617951/500000000000000000:ℚ) (13177174457124,13182485136812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (30974945474541,31137500502258), powerIntervalFromScaled (348459734399/205579776000:ℚ) (31261655977388,31427056162485)⟩,⟨powerIntervalFromScaled (1322381411344112689/1000000000000000000:ℚ) (15041165807530,15050135489622), powerIntervalFromScaled (691662315367317951/500000000000000000:ℚ) (16064458683410,16075583783765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33289278609761,33475144455200), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33587277257036,33776200480703)⟩,⟨powerIntervalFromScaled (1553814724866112689/1000000000000000000:ℚ) (19037137389039,19055045436172), powerIntervalFromScaled (809119531278217951/500000000000000000:ℚ) (20201132294799,20221887923553)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29524249019358,29672600787611), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056)⟩,⟨powerIntervalFromScaled (290775842406376307/250000000000000000:ℚ) (12469733394321,12473753657076), powerIntervalFromScaled (244053842998023463/200000000000000000:ℚ) (13375097934641,13380779719808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348459734399/205579776000:ℚ) (31261655977388,31427056162485), powerIntervalFromScaled (87485737021/51394944000:ℚ) (31549785622313,31718057433732)⟩,⟨powerIntervalFromScaled (334211016357126307/250000000000000000:ℚ) (15282080452658,15291548664784), powerIntervalFromScaled (279670753991543463/200000000000000000:ℚ) (16320057796532,16331736415566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33587277257036,33776200480703), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33886702609496,34078710304267)⟩,⟨powerIntervalFromScaled (392351548348326307/250000000000000000:ℚ) (19316835875302,19335418895624), powerIntervalFromScaled (326883811402243463/200000000000000000:ℚ) (20496871241601,20518366237056)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460)⟩,⟨powerIntervalFromScaled (1174936141487536767/1000000000000000000:ℚ) (12655488118634,12659841656391), powerIntervalFromScaled (61630938226111549/50000000000000000:ℚ) (13573297032048,13579354734076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (31549785622313,31718057433732), powerIntervalFromScaled (117142053923/68526592000:ℚ) (31839335374083,32010505360205)⟩,⟨powerIntervalFromScaled (1351282855509636767/1000000000000000000:ℚ) (15523798697195,15533772688429), powerIntervalFromScaled (70668014674836549/50000000000000000:ℚ) (16576538536786,16588778473277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33886702609496,34078710304267), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34187555605416,34382674941759)⟩,⟨powerIntervalFromScaled (1584974554227936767/1000000000000000000:ℚ) (19597400438746,19616666478992), powerIntervalFromScaled (82528862582606549/50000000000000000:ℚ) (20793561261618,20815804279299)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829)⟩,⟨powerIntervalFromScaled (23734545756217443/20000000000000000:ℚ) (12841448947139,12846140125510), powerIntervalFromScaled (622463771793162449/500000000000000000:ℚ) (13771754487195,13778192839306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (31839335374083,32010505360205), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32130306194038,32304400982445)⟩,⟨powerIntervalFromScaled (27313952278453443/20000000000000000:ℚ) (15766304848594,15776791803009), powerIntervalFromScaled (714172009673962449/500000000000000000:ℚ) (16833884804898,16846693791060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34187555605416,34382674941759), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34489837179840,34688095405595)⟩,⟨powerIntervalFromScaled (32010392741119443/20000000000000000:ℚ) (19878815513536,19898772551620), powerIntervalFromScaled (833356730831462449/500000000000000000:ℚ) (21091186359704,21114185984753)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214)⟩,⟨powerIntervalFromScaled (119847662778130759/100000000000000000:ℚ) (13027599338304,13032632447726), powerIntervalFromScaled (628597677997093731/500000000000000000:ℚ) (13970453216459,13977276873931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32130306194038,32304400982445), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32422699040115,32599745337353)⟩,⟨powerIntervalFromScaled (138008817484790759/100000000000000000:ℚ) (16009583381356,16020590418126), powerIntervalFromScaled (721652383754043731/500000000000000000:ℚ) (17092080666844,17105466368401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34489837179840,34688095405595), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34793548264616,34994972704765)⟩,⟨powerIntervalFromScaled (161604127342810759/100000000000000000:ℚ) (20161065682715,20181721627846), powerIntervalFromScaled (841413752124643731/500000000000000000:ℚ) (21389730688512,21413495435778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725)⟩,⟨powerIntervalFromScaled (1210183982456201519/1000000000000000000:ℚ) (13213922926747,13219302182719), powerIntervalFromScaled (1269422007585646313/1000000000000000000:ℚ) (14169376310940,14176589851327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32422699040115,32599745337353), powerIntervalFromScaled (14828158451/8565824000:ℚ) (32716514866877,32896539458220)⟩,⟨powerIntervalFromScaled (1394454374273701519/1000000000000000000:ℚ) (16253618933048,16265153106555), powerIntervalFromScaled (1458242359935146313/1000000000000000000:ℚ) (17351110349972,17365080366246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34793548264616,34994972704765), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35098689788409,35303307844859)⟩,⟨powerIntervalFromScaled (1631539296723801519/1000000000000000000:ℚ) (20444135675028,20465498367817), powerIntervalFromScaled (1698919198599046313/1000000000000000000:ℚ) (21689178545374,21713716859497)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561)⟩,⟨powerIntervalFromScaled (1221849174728896973/1000000000000000000:ℚ) (13400403519493,13406133062826), powerIntervalFromScaled (40050228318425571/31250000000000000:ℚ) (14368507032813,14376114956166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (32716514866877,32896539458220), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33011754625533,33194784374754)⟩,⟨powerIntervalFromScaled (1408796049961596973/1000000000000000000:ℚ) (16498396300474,16510464600417), powerIntervalFromScaled (2877259024431481/1953125000000000:ℚ) (17610958239265,17625520103255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35098689788409,35303307844859), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35405262676731,35613101828092)⟩,⟨powerIntervalFromScaled (1647013542114796973/1000000000000000000:ℚ) (20728010361816,20750087574398), powerIntervalFromScaled (26796693216292473/15625000000000000:ℚ) (21989514369259,22014834624762)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024)⟩,⟨powerIntervalFromScaled (1233472029293043977/1000000000000000000:ℚ) (13587025092352,13593108989414), powerIntervalFromScaled (646875530792794557/500000000000000000:ℚ) (14567828811793,14575835540889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33011754625533,33194784374754), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33308419263972,33494481113106)⟩,⟨powerIntervalFromScaled (1423113041410543977/1000000000000000000:ℚ) (16743900435971,16756509787476), powerIntervalFromScaled (744023687496894557/500000000000000000:ℚ) (17871608873745,17886770052218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35405262676731,35613101828092), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35713267851963,35924355653327)⟩,⟨powerIntervalFromScaled (1662463846530343977/1000000000000000000:ℚ) (21012674754038,21035474190184), powerIntervalFromScaled (865517414507944557/500000000000000000:ℚ) (22290722737854,22316833239233)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547)⟩,⟨powerIntervalFromScaled (311263093152137943/250000000000000000:ℚ) (13773771786443,13780214029411), powerIntervalFromScaled (8161581784166993/6250000000000000:ℚ) (14767325241752,14775735122320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33308419263972,33494481113106), powerIntervalFromScaled (120108481293/68526592000:ℚ) (33606509726780,33795630695899)⟩,⟨powerIntervalFromScaled (359351297456137943/250000000000000000:ℚ) (16990116443872,17003273707609), powerIntervalFromScaled (9393215318761993/6250000000000000:ℚ) (18133046943000,18148814836580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35713267851963,35924355653327), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36022706233380,36237070316102)⟩,⟨powerIntervalFromScaled (419472512155912943/250000000000000000:ℚ) (21298113999385,21321643294625), powerIntervalFromScaled (2729778770347217/1562500000000000:ℚ) (22592788364731,22619697346553)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710)⟩,⟨powerIntervalFromScaled (628295016434346059/500000000000000000:ℚ) (13960627904842,13967432411951), powerIntervalFromScaled (658956595701832131/500000000000000000:ℚ) (14966980077438,14975797378391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (33606509726780,33795630695899), powerIntervalFromScaled (90452164391/51394944000:ℚ) (33906026955273,34098234142254)⟩,⟨powerIntervalFromScaled (725836169039546059/500000000000000000:ℚ) (17237029577064,17250741549359), powerIntervalFromScaled (758878838979032131/500000000000000000:ℚ) (18395257283847,18411639227109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36022706233380,36237070316102), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36333578737167,36551246808655)⟩,⟨powerIntervalFromScaled (846645994369546059/500000000000000000:ℚ) (21584313379496,21608580101236), powerIntervalFromScaled (881529472299082131/500000000000000000:ℚ) (22895696096621,22923411723616)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262)⟩,⟨powerIntervalFromScaled (1268084839967504749/1000000000000000000:ℚ) (14147577909343,14154748525145), powerIntervalFromScaled (664965597404613263/500000000000000000:ℚ) (15166777231314,15176006144986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (33906026955273,34098234142254), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34206971887515,34402292467815)⟩,⟨powerIntervalFromScaled (1465914330690004749/1000000000000000000:ℚ) (17484625233698,17498898646651), powerIntervalFromScaled (766288443532263263/500000000000000000:ℚ) (18658224877100,18675228138663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36333578737167,36551246808655), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36645886276452,36866886119945)⟩,⟨powerIntervalFromScaled (1708669508879404749/1000000000000000000:ℚ) (21871258307244,21896269954892), powerIntervalFromScaled (889518126138763263/500000000000000000:ℚ) (23199430910751,23227961277911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142)⟩,⟨powerIntervalFromScaled (63976831273405249/50000000000000000:ℚ) (14334606417335,14342146912953), powerIntervalFromScaled (134190691290459097/100000000000000000:ℚ) (15366700770519,15376345412897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34206971887515,34402292467815), powerIntervalFromScaled (60795847489/34263296000:ℚ) (34509345458346,34707806684777)⟩,⟨powerIntervalFromScaled (74006550689090249/50000000000000000:ℚ) (17732888953986,17747730475591), powerIntervalFromScaled (154737191126809097/100000000000000000:ℚ) (18921934844467,18939566627090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36645886276452,36866886119945), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36959629761318,37183989235678)⟩,⟨powerIntervalFromScaled (86201122633775249/50000000000000000:ℚ) (22158934324143,22184698329227), powerIntervalFromScaled (179499016635819097/100000000000000000:ℚ) (23503977912292,23533331044974)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501)⟩,⟨powerIntervalFromScaled (322736305643104751/250000000000000000:ℚ) (14521698198795,14529612272182), powerIntervalFromScaled (676920082342833191/500000000000000000:ℚ) (15566734913915,15576799324880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (34509345458346,34707806684777), powerIntervalFromScaled (366258298619/205579776000:ℚ) (34813148599406,35014777801909)⟩,⟨powerIntervalFromScaled (373580558764529751/250000000000000000:ℚ) (17981806417137,17997222651404), powerIntervalFromScaled (781071292613233191/500000000000000000:ℚ) (19186372445525,19204639886211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36959629761318,37183989235678), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37274810098832,37502557138330)⟩,⟨powerIntervalFromScaled (434837666338829751/250000000000000000:ℚ) (22447327097801,22473850824100), powerIntervalFromScaled (905460259434283191/500000000000000000:ℚ) (23809322331867,23839506185891)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716)⟩,⟨powerIntervalFromScaled (130231046609173411/100000000000000000:ℚ) (14708838173387,14717129449586), powerIntervalFromScaled (1365730770890992647/1000000000000000000:ℚ) (15766864029252,15777352172820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (34813148599406,35014777801909), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35118382239157,35323206824584)⟩,⟨powerIntervalFromScaled (150848784377273411/100000000000000000:ℚ) (18231363438393,18247360925468), powerIntervalFromScaled (1576888745277792647/1000000000000000000:ℚ) (19451523074848,19470433244939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37274810098832,37502557138330), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37591428193066,37822590807169)⟩,⟨powerIntervalFromScaled (175465399371533411/100000000000000000:ℚ) (22736422419494,22763713163159), powerIntervalFromScaled (1826827143536292647/1000000000000000000:ℚ) (24115449523159,24146471984915)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416)⟩,⟨powerIntervalFromScaled (52545287696663913/40000000000000000:ℚ) (14896011407636,14904683439045), powerIntervalFromScaled (68878927698508587/50000000000000000:ℚ) (15967072630420,15977988394983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35118382239157,35323206824584), powerIntervalFromScaled (123074908663/68526592000:ℚ) (35425047302910,35633094754800)⟩,⟨powerIntervalFromScaled (60905107627999913/40000000000000000:ℚ) (18481545966143,18498131182433), powerIntervalFromScaled (79580511470428587/50000000000000000:ℚ) (19717372259183,19736932164465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37591428193066,37822590807169), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37909484945114,38144091218282)⟩,⟨powerIntervalFromScaled (70797291443635913/40000000000000000:ℚ) (23026206201777,23054271191461), powerIntervalFromScaled (92135493787838587/50000000000000000:ℚ) (24422344960580,24454213847127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500)⟩,⟨powerIntervalFromScaled (165613779936215439/125000000000000000:ℚ) (15083203112236,15092259378869), powerIntervalFromScaled (1389383338053303023/1000000000000000000:ℚ) (16167345374796,16178692573372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (35425047302910,35633094754800), powerIntervalFromScaled (185353969837/102789888000:ℚ) (35733144712845,35944442591206)⟩,⟨powerIntervalFromScaled (192092703513552939/125000000000000000:ℚ) (18732340079176,18749519437475), powerIntervalFromScaled (1606306877223903023/1000000000000000000:ℚ) (19983905654744,20004122235552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37909484945114,38144091218282), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38228981253119,38467059344590)⟩,⟨powerIntervalFromScaled (223148174041102939/125000000000000000:ℚ) (23316664476197,23345510873183), powerIntervalFromScaled (1858568552562303023/1000000000000000000:ℚ) (24729994236998,24762717296177)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33867110033015,34058915519155)⟩,⟨powerIntervalFromScaled (167018055847261727/125000000000000000:ℚ) (15270398639419,15279842549174), powerIntervalFromScaled (1401144948920756849/1000000000000000000:ℚ) (16367667060676,16379449431151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (35733144712845,35944442591206), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36042675388036,36257251329126)⟩,⟨powerIntervalFromScaled (193853688716586727/125000000000000000:ℚ) (18983731983990,19001511833606), powerIntervalFromScaled (1620978529917856849/1000000000000000000:ℚ) (20251109044589,20271989175915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38228981253119,38467059344590), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38549918012291,38791496155881)⟩,⟨powerIntervalFromScaled (225051645470011727/125000000000000000:ℚ) (23607783391063,23637418289394), powerIntervalFromScaled (1874403012593356849/1000000000000000000:ℚ) (25038383061570,25071967972108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33867110033015,34058915519155), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875)⟩,⟨powerIntervalFromScaled (269466931049151129/200000000000000000:ℚ) (15457583480417,15467418369343), powerIntervalFromScaled (1412863213974739701/1000000000000000000:ℚ) (16568022624800,16580243830181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36042675388036,36257251329126), powerIntervalFromScaled (31139530587/17131648000:ℚ) (36353640244472,36571521960587)⟩,⟨powerIntervalFromScaled (312978238149571129/200000000000000000:ℚ) (19235708012207,19254094639091), powerIntervalFromScaled (1635625030245939701/1000000000000000000:ℚ) (20518968336109,20540518827708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38549918012291,38791496155881), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38872296114929,39117402618822)⟩,⟨powerIntervalFromScaled (363123090634671129/200000000000000000:ℚ) (23899549209291,23929979635899), powerIntervalFromScaled (1890213096069439701/1000000000000000000:ℚ) (25347497257610,25381951629233)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34432510877170,34630172871482)⟩,⟨powerIntervalFromScaled (1358480707328340689/1000000000000000000:ℚ) (15644743263023,15654972395588), powerIntervalFromScaled (1424537962210157179/1000000000000000000:ℚ) (16768397139944,16781060768608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (36353640244472,36571521960587), powerIntervalFromScaled (375157580729/205579776000:ℚ) (36666040195083,36887255474336)⟩,⟨powerIntervalFromScaled (1578926527743340689/1000000000000000000:ℚ) (19488254618073,19507254244948), powerIntervalFromScaled (1650246222495557179/1000000000000000000:ℚ) (20787469558543,20809697155042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38872296114929,39117402618822), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39196116450440,39444779696988)⟩,⟨powerIntervalFromScaled (1830792114789040689/1000000000000000000:ℚ) (24191948306307,24223181221147), powerIntervalFromScaled (1905998644760757179/1000000000000000000:ℚ) (25657322760529,25692654134067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34432510877170,34630172871482), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142)⟩,⟨powerIntervalFromScaled (1369582446907088091/1000000000000000000:ℚ) (15831863749206,15842490318567), powerIntervalFromScaled (718084512093785337/500000000000000000:ℚ) (16968775812599,16981885378547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (36666040195083,36887255474336), powerIntervalFromScaled (188320397207/102789888000:ℚ) (36979876149758,37204452855873)⟩,⟨powerIntervalFromScaled (1592935378698388091/1000000000000000000:ℚ) (19741358376038,19760977162528), powerIntervalFromScaled (832420976230335337/500000000000000000:ℚ) (21056598860639,21079510241651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39196116450440,39444779696988), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39521379905363,39773628350881)⟩,⟨powerIntervalFromScaled (1845943004234088091/1000000000000000000:ℚ) (24484967168017,24517009464200), powerIntervalFromScaled (960879750980735337/500000000000000000:ℚ) (25967845615841,26004061463346)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35002942114905,35206556733385)⟩,⟨powerIntervalFromScaled (1380639719284330963/1000000000000000000:ℚ) (16018930832825,16029957961104), powerIntervalFromScaled (361939058001469357/250000000000000000:ℚ) (17169143980724,17182702923835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (36979876149758,37204452855873), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37295149015371,37523115087465)⟩,⟨powerIntervalFromScaled (1606917602957230963/1000000000000000000:ℚ) (19995005978404,20015250021170), powerIntervalFromScaled (419853016853469357/250000000000000000:ℚ) (21326342508335,21349944288567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39521379905363,39773628350881), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39848087363386,40103949537952)⟩,⟨powerIntervalFromScaled (1861067978517730963/1000000000000000000:ℚ) (24778592388840,24811450892765), powerIntervalFromScaled (484373878115644357/250000000000000000:ℚ) (26279051977222,26316159702080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35002942114905,35206556733385), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125)⟩,⟨powerIntervalFromScaled (695826185579692527/500000000000000000:ℚ) (16205930537410,16217361275960), powerIntervalFromScaled (18241242740957117/12500000000000000:ℚ) (17369487111569,17383498797857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37295149015371,37523115087465), powerIntervalFromScaled (47450902723/25697472000:ℚ) (37611859695800,37843243148175)⟩,⟨powerIntervalFromScaled (810436530602992527/500000000000000000:ℚ) (20249184233071,20270059565942), powerIntervalFromScaled (21174455201019617/12500000000000000:ℚ) (21596686882544,21620985611918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39848087363386,40103949537952), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40176239705365,40435744212620)⟩,⟨powerIntervalFromScaled (938083448003742527/500000000000000000:ℚ) (25072810669796,25106492141285), powerIntervalFromScaled (24415081531575867/12500000000000000:ℚ) (26590928104628,26628935041670)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35578409872513,35788073738675)⟩,⟨powerIntervalFromScaled (701310125302218709/500000000000000000:ℚ) (16392849013998,16404686343685), powerIntervalFromScaled (367699605274372973/250000000000000000:ℚ) (17569790799560,17584258521429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (37611859695800,37843243148175), powerIntervalFromScaled (381090435469/205579776000:ℚ) (37930009091951,38164838013885)⟩,⟨powerIntervalFromScaled (817400807724418709/500000000000000000:ℚ) (20503880061327,20525392655433), powerIntervalFromScaled (427118712154622973/250000000000000000:ℚ) (21867618477002,21892620640764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40176239705365,40435744212620), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40505837809348,40769013326299)⟩,⟨powerIntervalFromScaled (945619808202668709/500000000000000000:ℚ) (25367608816639,25402119949075), powerIntervalFromScaled (492223094964972973/250000000000000000:ℚ) (26903460362470,26942373778092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35578409872513,35788073738675), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767)⟩,⟨powerIntervalFromScaled (141354320704228831/100000000000000000:ℚ) (16579672539064,16591919370539), powerIntervalFromScaled (741126537014171617/500000000000000000:ℚ) (17770040764258,17784967740767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (37930009091951,38164838013885), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38249598101775,38487900657315)⟩,⟨powerIntervalFromScaled (164870312898608831/100000000000000000:ℚ) (20759080495729,20781236259639), powerIntervalFromScaled (861483608291571617/500000000000000000:ℚ) (22139123896175,22164835915015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40505837809348,40769013326299), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40836882550592,41103757827412)⟩,⟨powerIntervalFromScaled (190628600072578831/100000000000000000:ℚ) (25662973738068,25698321158527), powerIntervalFromScaled (992276466796421617/500000000000000000:ℚ) (27216635217833,27256462310111)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36158920237414,36374730479567)⟩,⟨powerIntervalFromScaled (712210545611596541/500000000000000000:ℚ) (16766387512494,16779046686469), powerIntervalFromScaled (298732643213224949/200000000000000000:ℚ) (17970222848377,17985612225497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38249598101775,38487900657315), powerIntervalFromScaled (22591580167/12092928000:ℚ) (38570627620296,38812432048050)⟩,⟨powerIntervalFromScaled (831288733195746541/500000000000000000:ℚ) (21014772678033,21037577457888), powerIntervalFromScaled (347486674582884949/200000000000000000:ℚ) (22411189853246,22437618083416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40836882550592,41103757827412), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41169374801581,41439978661415)⟩,⟨powerIntervalFromScaled (960652955636596541/500000000000000000:ℚ) (25958892443968,25995082713361), powerIntervalFromScaled (400037606850184949/200000000000000000:ℚ) (27530439238756,27571187137565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36158920237414,36374730479567), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698)⟩,⟨powerIntervalFromScaled (1435253755203406231/1000000000000000000:ℚ) (16952980455628,16966054743155), powerIntervalFromScaled (60201147464851141/40000000000000000:ℚ) (18170323015861,18186177866737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (38570627620296,38812432048050), powerIntervalFromScaled (96385019131/51394944000:ℚ) (38893098539624,39138433152559)⟩,⟨powerIntervalFromScaled (1676424493491606231/1000000000000000000:ℚ) (21270943857206,21294403436859), powerIntervalFromScaled (70074926876295141/40000000000000000:ℚ) (22683803168136,22710953901566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41169374801581,41439978661415), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41503315432050,41777676770819)⟩,⟨powerIntervalFromScaled (1936299211620106231/1000000000000000000:ℚ) (26255352043706,26292391656912), powerIntervalFromScaled (80631901349335141/40000000000000000:ℚ) (27844859092549,27886534859682)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36744479258690,36966533507251)⟩,⟨powerIntervalFromScaled (289208210464710197/200000000000000000:ℚ) (17139438009364,17152930112117), powerIntervalFromScaled (758174663247383809/500000000000000000:ℚ) (18370327350025,18386650675240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (38893098539624,39138433152559), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39217011748983,39465904934217)⟩,⟨powerIntervalFromScaled (338048815468770197/200000000000000000:ℚ) (21527581387470,21551701488623), powerIntervalFromScaled (883143234595683809/500000000000000000:ℚ) (22956950765617,22984830230039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41503315432050,41777676770819), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41838705308996,42116853095206)⟩,⟨powerIntervalFromScaled (390253153317290197/200000000000000000:ℚ) (26552339744484,26590235130493), powerIntervalFromScaled (1015690642645133809/500000000000000000:ℚ) (28159881544170,28202492173456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36744479258690,36966533507251), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806)⟩,⟨powerIntervalFromScaled (45524463662111821/31250000000000000:ℚ) (17325746932312,17339659482863), powerIntervalFromScaled (381906244463728939/250000000000000000:ℚ) (18570222051735,18587016779579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39217011748983,39465904934217), powerIntervalFromScaled (194253251947/102789888000:ℚ) (39542368134727,39794848353329)⟩,⟨powerIntervalFromScaled (26625563847138723/15625000000000000:ℚ) (21784672726441,21809459008782), powerIntervalFromScaled (445168280426803939/250000000000000000:ℚ) (23230619673454,23259234032523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41838705308996,42116853095206), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42175545296707,42457508571252)⟩,⟨powerIntervalFromScaled (61443920069318071/31250000000000000:ℚ) (26849842849714,26888600371763), powerIntervalFromScaled (511734785874878939/250000000000000000:ℚ) (28475493454629,28519045872058)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37335092947606,37563489332450)⟩,⟨powerIntervalFromScaled (1467478965643027841/1000000000000000000:ℚ) (17511894099023,17526229661125), powerIntervalFromScaled (1538855484216202483/1000000000000000000:ℚ) (18769993437676,18787262424407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (39542368134727,39794848353329), powerIntervalFromScaled (389989717579/205579776000:ℚ) (39869168580359,40125264367150)⟩,⟨powerIntervalFromScaled (1717800389570627841/1000000000000000000:ℚ) (22042205433302,22067663494648), powerIntervalFromScaled (1795032987686202483/1000000000000000000:ℚ) (23504797020624,23534152374039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42175545296707,42457508571252), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42513836256770,42799644132747)⟩,⟨powerIntervalFromScaled (1981118105768627841/1000000000000000000:ℚ) (27147848757485,27187474713201), powerIntervalFromScaled (2062470964245902483/1000000000000000000:ℚ) (28791681779463,28836182843305)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37335092947606,37563489332450), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (739064647380187231/500000000000000000:ℚ) (17697866498242,17712627567112), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (39869168580359,40125264367150), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40197413966557,40457153929907)⟩,⟨powerIntervalFromScaled (865768429017837231/500000000000000000:ℚ) (22300167167012,22326302543447), powerIntervalFromScaled (1809365926628356127/1000000000000000000:ℚ) (23779470035572,23809572419199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42513836256770,42799644132747), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (998001812838387231/500000000000000000:ℚ) (27446344959001,27486845580540), powerIntervalFromScaled (2077976604698856127/1000000000000000000:ℚ) (29108433567217,29153890068145)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T3Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T3Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T3Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T3Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T3Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T3Pack4Fast.wy smallRowParametersB6T3Pack4Fast.wz smallRowParametersB6T3Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5050602273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4476666273129/8000000000000:ℚ)):ℝ)*|v|^p+(((2101/10000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5547721273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3844449273129/8000000000000:ℚ)):ℝ)*|v|^p+(((21849/100000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T2Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T3Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
