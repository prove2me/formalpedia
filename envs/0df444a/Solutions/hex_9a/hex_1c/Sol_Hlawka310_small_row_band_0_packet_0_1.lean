-- Prove2me | solution 1 for Hlawka310.small_row_band_0_packet_0_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:30:26.191791+00:00
-- url     : https://prove2.me/submissions/056a2e2a-c076-4a07-8dbd-2241a599295e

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

def smallRowParametersB0T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(4816969273129/8000000000000:ℚ),(4214633273129/8000000000000:ℚ),(53983/200000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (232871063/1606092000:ℚ) (169995793600,173310439744)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52368063065047577/100000000000000000:ℚ) (3848474905694,3854097324061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (580536906276,588421402181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (169995793600,173310439744), powerIntervalFromScaled (882523/3212184:ℚ) (654836764769,663351626007)⟩,⟨powerIntervalFromScaled (445017635499133111/1000000000000000000:ℚ) (3026479968135,3032015069516), powerIntervalFromScaled (346191019866715257/500000000000000000:ℚ) (5811924733117,5816748590433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956), powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092)⟩,⟨powerIntervalFromScaled (403489026290633111/1000000000000000000:ℚ) (2618982222095,2624352206368), powerIntervalFromScaled (332008477896565257/500000000000000000:ℚ) (5463897998810,5468949260027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (580536906276,588421402181), powerIntervalFromScaled (1557/4000:ℚ) (1365785163945,1378732790614)⟩,⟨powerIntervalFromScaled (373479519038433111/1000000000000000000:ℚ) (2336599666184,2341799075029), powerIntervalFromScaled (325663964232915257/500000000000000000:ℚ) (5310469167335,5315610045753)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (654836764769,663351626007), powerIntervalFromScaled (1090913437/3212184000:ℚ) (1024209122011,1035329862501)⟩,⟨powerIntervalFromScaled (301938970368460337/500000000000000000:ℚ) (4749405427079,4754814779772), powerIntervalFromScaled (363640393874575019/500000000000000000:ℚ) (6249510175560,6254003124912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349)⟩,⟨powerIntervalFromScaled (279157829326060337/500000000000000000:ℚ) (4230058599498,4235626260299), powerIntervalFromScaled (343019230180625019/500000000000000000:ℚ) (5733491335719,5738369291578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1365785163945,1378732790614), powerIntervalFromScaled (3633/8000:ℚ) (1890776156115,1905760682489)⟩,⟨powerIntervalFromScaled (258417429369060337/500000000000000000:ℚ) (3774441109192,3780067622015), powerIntervalFromScaled (328092973915775019/500000000000000000:ℚ) (5369043101777,5374150556201)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (1024209122011,1035329862501), powerIntervalFromScaled (2390217311/6424368000:ℚ) (1241597192680,1253933924616)⟩,⟨powerIntervalFromScaled (83179809489845631/125000000000000000:ℚ) (5481173873758,5486214628390), powerIntervalFromScaled (728396225928288703/1000000000000000000:ℚ) (6263664537230,6268145983083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349), powerIntervalFromScaled (296642737/685265920:ℚ) (1709032713718,1723402148625)⟩,⟨powerIntervalFromScaled (77311456689733131/125000000000000000:ℚ) (4920044226690,4925382126842), powerIntervalFromScaled (683066973116488703/1000000000000000000:ℚ) (5696869634340,5701772289577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1890776156115,1905760682489), powerIntervalFromScaled (1557/3200:ℚ) (2187069168307,2202881480844)⟩,⟨powerIntervalFromScaled (71317965036995631/125000000000000000:ℚ) (4367531430465,4373066209291), powerIntervalFromScaled (641739522517888703/1000000000000000000:ℚ) (5195470410707,5200674028816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/6424368000:ℚ) (1241597192680,1253933924616), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (169869494749207519/250000000000000000:ℚ) (5652738611468,5657670552643), powerIntervalFromScaled (185576064463482311/250000000000000000:ℚ) (6441014986005,6445348190052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/685265920:ℚ) (1709032713718,1723402148625), powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024)⟩,⟨powerIntervalFromScaled (157894734286907519/250000000000000000:ℚ) (5074499102158,5079764518727), powerIntervalFromScaled (173890176437532311/250000000000000000:ℚ) (5851355530814,5856151578976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2187069168307,2202881480844), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (144167905398032519/250000000000000000:ℚ) (4436955230796,4442470877571), powerIntervalFromScaled (161939265072807311/250000000000000000:ℚ) (5267547005342,5272711750274)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (561399637/1284873600:ℚ) (1742885001727,1757375693867)⟩,⟨powerIntervalFromScaled (172227359264135241/250000000000000000:ℚ) (5768946129333,5773799832337), powerIntervalFromScaled (751612211224869039/1000000000000000000:ℚ) (6560595608855,6564824635771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024), powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848)⟩,⟨powerIntervalFromScaled (160124383514610241/250000000000000000:ℚ) (5180634103648,5185845534518), powerIntervalFromScaled (703885678053269039/1000000000000000000:ℚ) (5955031934366,5959752933352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (8823/16000:ℚ) (2848112800988,2865116084784)⟩,⟨powerIntervalFromScaled (144533849491210241/250000000000000000:ℚ) (4453590731385,4459101546130), powerIntervalFromScaled (649108251711469039/1000000000000000000:ℚ) (5283775233511,5288931017466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1742885001727,1757375693867), powerIntervalFromScaled (1507694311/3212184000:ℚ) (2027179380487,2042570481311)⟩,⟨powerIntervalFromScaled (346865041640418441/500000000000000000:ℚ) (5828636474893,5833448595747), powerIntervalFromScaled (756316563996169547/1000000000000000000:ℚ) (6621302464585,6625477326490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848), powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133)⟩,⟨powerIntervalFromScaled (322625525249318441/500000000000000000:ℚ) (5237491714842,5242672853910), powerIntervalFromScaled (708046124571269547/1000000000000000000:ℚ) (6007064403567,6011746695066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2848112800988,2865116084784), powerIntervalFromScaled (4671/8000:ℚ) (3213179203397,3230514901177)⟩,⟨powerIntervalFromScaled (287467820647118441/500000000000000000:ℚ) (4417252242372,4422773488834), powerIntervalFromScaled (645793784070069547/1000000000000000000:ℚ) (5243996166155,5249173779560)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (27/64:ℚ) (1618593519614,1632623183923)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (2027179380487,2042570481311), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2177819044826,2193608543142)⟩,⟨powerIntervalFromScaled (14192163959118403/20000000000000000:ℚ) (6026638086469,6031305638360), powerIntervalFromScaled (371222444668974417/500000000000000000:ℚ) (6442816413992,6447148073659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2660297254458,2677044655630)⟩,⟨powerIntervalFromScaled (13225291734142403/20000000000000000:ℚ) (5430498238397,5435569575299), powerIntervalFromScaled (347038324950974417/500000000000000000:ℚ) (5832935373705,5837744463646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3213179203397,3230514901177), powerIntervalFromScaled (19203/32000:ℚ) (3404413535828,3421843299886)⟩,⟨powerIntervalFromScaled (11735694445630403/20000000000000000:ℚ) (4552297188071,4557777390387), powerIntervalFromScaled (311922453523474417/500000000000000000:ℚ) (4983036618669,4988345839105)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1618593519614,1632623183923), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2177819044826,2193608543142), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2334148882910,2350299484495)⟩,⟨powerIntervalFromScaled (708550767722687213/1000000000000000000:ℚ) (6013385627910,6018063169963), powerIntervalFromScaled (92669034649720701/125000000000000000:ℚ) (6428824803173,6433168437732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2660297254458,2677044655630), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582)⟩,⟨powerIntervalFromScaled (660456153813987213/1000000000000000000:ℚ) (5420700534172,5425777700753), powerIntervalFromScaled (86638057029320701/125000000000000000:ℚ) (5820878630234,5825696208448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19203/32000:ℚ) (3404413535828,3421843299886), powerIntervalFromScaled (9861/16000:ℚ) (3601472141026,3618945558869)⟩,⟨powerIntervalFromScaled (581686160285287213/1000000000000000000:ℚ) (4494027708362,4499526382281), powerIntervalFromScaled (77336603512195701/125000000000000000:ℚ) (4922406794572,4927743641221)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2334148882910,2350299484495), powerIntervalFromScaled (429021187/803046000:ℚ) (2663960915252,2680713895714)⟩,⟨powerIntervalFromScaled (344768802474248771/500000000000000000:ℚ) (5776713011991,5781561357535), powerIntervalFromScaled (375956289757849861/500000000000000000:ℚ) (6564466288624,6568691887495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582), powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326)⟩,⟨powerIntervalFromScaled (321142152443648771/500000000000000000:ℚ) (5201982484169,5207182652582), powerIntervalFromScaled (351949535290999861/500000000000000000:ℚ) (5955199193144,5959920068814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3601472141026,3618945558869), powerIntervalFromScaled (519/800:ℚ) (4013130223199,4030532976874)⟩,⟨powerIntervalFromScaled (277277848416248771/500000000000000000:ℚ) (4188073550870,4193649902834), powerIntervalFromScaled (312590126852049861/500000000000000000:ℚ) (4998790046386,5004091903650)⟩⟩])

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2663960915252,2680713895714), powerIntervalFromScaled (3640559933/6424368000:ℚ) (3016773503279,3033956342780)⟩,⟨powerIntervalFromScaled (680528629900832831/1000000000000000000:ℚ) (5665646172024,5670569601849), powerIntervalFromScaled (742809326488681887/1000000000000000000:ℚ) (6447485451098,6451813104379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303)⟩,⟨powerIntervalFromScaled (634578481348532831/1000000000000000000:ℚ) (5110115797000,5115363471765), powerIntervalFromScaled (695608987903281887/1000000000000000000:ℚ) (5851955125332,5856750747481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (4013130223199,4030532976874), powerIntervalFromScaled (10899/16000:ℚ) (4448285706634,4465396286190)⟩,⟨powerIntervalFromScaled (537384635559832831/1000000000000000000:ℚ) (3998063133808,4003670677642), powerIntervalFromScaled (607892395693981887/1000000000000000000:ℚ) (4796086962680,4801477685162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (3016773503279,3033956342780), powerIntervalFromScaled (384895037/642436800:ℚ) (3392736343332,3410161853450)⟩,⟨powerIntervalFromScaled (666917226750882227/1000000000000000000:ℚ) (5499163937709,5504193662991), powerIntervalFromScaled (364556380844030749/500000000000000000:ℚ) (6272762470815,6277236496813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756)⟩,⟨powerIntervalFromScaled (622736660720282227/1000000000000000000:ℚ) (4969974538211,4975289806177), powerIntervalFromScaled (341594750494780749/500000000000000000:ℚ) (5698378216041,5703279860907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10899/16000:ℚ) (4448285706634,4465396286190), powerIntervalFromScaled (5709/8000:ℚ) (4907065083807,4923649368570)⟩,⟨powerIntervalFromScaled (515568475238882227/1000000000000000000:ℚ) (3760796693266,3766423719705), powerIntervalFromScaled (292980770676280749/500000000000000000:ℚ) (4542872990398,4548356257871)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3392736343332,3410161853450), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (606459549903867579/1000000000000000000:ℚ) (4779408412676,4784805871504), powerIntervalFromScaled (181976034275862333/250000000000000000:ℚ) (6257418898869,6261905426692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756), powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760)⟩,⟨powerIntervalFromScaled (567234327030467579/1000000000000000000:ℚ) (4330186033545,4335730408150), powerIntervalFromScaled (170931736753412333/250000000000000000:ℚ) (5704996854625,5709894059459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4907065083807,4923649368570), powerIntervalFromScaled (1557/2000:ℚ) (5895975655718,5910756867631)⟩,⟨powerIntervalFromScaled (438580753043367579/1000000000000000000:ℚ) (2962081356438,2967596258320), powerIntervalFromScaled (144117815763987333/250000000000000000:ℚ) (4434679762516,4440196062833)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (110127976142335161/500000000000000000:ℚ) (1071608279363,1075273539886), powerIntervalFromScaled (353111246585262769/500000000000000000:ℚ) (5984239251844,5988938608332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (110127976142335161/500000000000000000:ℚ) (1071608279363,1075273539886), powerIntervalFromScaled (333481566119512769/500000000000000000:ℚ) (5499722715141,5504752096407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5895975655718,5910756867631), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (269046217214212769/500000000000000000:ℚ) (4005839072138,4011445606010)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (519/400:ℚ) (17279273137957,17324333814590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (604743381459/1000000000000:ℚ) (4759456627513,4764862027855)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893), powerIntervalFromScaled (527096249/401523000:ℚ) (17708303064570,17756556229877)⟩,⟨powerIntervalFromScaled (151731600333632831/1000000000000000000:ℚ) (618176152479,620812448521), powerIntervalFromScaled (146863348606087333/250000000000000000:ℚ) (4559957125685,4565434814687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16513746239175,16553238281135)⟩,⟨powerIntervalFromScaled (80370801901032831/1000000000000000000:ℚ) (241944938095,243325454898), powerIntervalFromScaled (116780399887537333/250000000000000000:ℚ) (3250990044590,3256579457013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17279273137957,17324333814590), powerIntervalFromScaled (5709/4000:ℚ) (21108146928260,21183372787245)⟩,⟨powerIntervalFromScaled (456471577974532831/1000000000000000000:ℚ) (3142170948322,3147737102712), powerIntervalFromScaled (232533762540287333/250000000000000000:ℚ) (8986031150065,8987500052989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17708303064570,17756556229877), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063)⟩,⟨powerIntervalFromScaled (95024328225060241/250000000000000000:ℚ) (2397975291327,2403216009907), powerIntervalFromScaled (448150990156499861/500000000000000000:ℚ) (8507727538448,8509829824937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16513746239175,16553238281135), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (65160407590185241/250000000000000000:ℚ) (1373945148156,1378120785092), powerIntervalFromScaled (359432623912099861/500000000000000000:ℚ) (6143054785379,6147632675906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21108146928260,21183372787245), powerIntervalFromScaled (1557/1000:ℚ) (25339969416917,25452413637582)⟩,⟨powerIntervalFromScaled (180020424817310241/250000000000000000:ℚ) (6158406220019,6162972034330), powerIntervalFromScaled (637594415782449861/500000000000000000:ℚ) (14309017296709,14316869687762)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23673371979559,23770718732857)⟩,⟨powerIntervalFromScaled (86735497130133131/125000000000000000:ℚ) (5830545285278,5835356060935), powerIntervalFromScaled (247038962601907311/250000000000000000:ℚ) (9825651877277,9825916090202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392)⟩,⟨powerIntervalFromScaled (64737358029108131/125000000000000000:ℚ) (3785917355839,3791543378267), powerIntervalFromScaled (194727628715282311/250000000000000000:ℚ) (6915362957576,6919263552700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25339969416917,25452413637582), powerIntervalFromScaled (519/320:ℚ) (27608098579502,27741929951765)⟩,⟨powerIntervalFromScaled (133681101259008131/125000000000000000:ℚ) (11040275413747,11041948484453), powerIntervalFromScaled (346319243074607311/250000000000000000:ℚ) (16166484095782,16178378920435)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23673371979559,23770718732857), powerIntervalFromScaled (9892273043/6424368000:ℚ) (24755855456740,24862946481771)⟩,⟨powerIntervalFromScaled (43114295878809309/50000000000000000:ℚ) (8035428707665,8038116126935), powerIntervalFromScaled (511839556201575019/500000000000000000:ℚ) (10350964723557,10351511442520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392), powerIntervalFromScaled (296642737/201548800:ℚ) (22516057851838,22603250123154)⟩,⟨powerIntervalFromScaled (32742025851349309/50000000000000000:ℚ) (5352800275982,5357917097329), powerIntervalFromScaled (398854738270725019/500000000000000000:ℚ) (7163151833728,7166806455084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (27608098579502,27741929951765), powerIntervalFromScaled (26469/16000:ℚ) (28780402126703,28925643758043)⟩,⟨powerIntervalFromScaled (62787928878524309/50000000000000000:ℚ) (13988820823030,13996012496653), powerIntervalFromScaled (714974420015175019/500000000000000000:ℚ) (16940729621190,16954408487552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (9892273043/6424368000:ℚ) (24755855456740,24862946481771), powerIntervalFromScaled (252516587/160609200:ℚ) (25863716610202,25981015856721)⟩,⟨powerIntervalFromScaled (463808236330510337/500000000000000000:ℚ) (8950135699099,8951653511355), powerIntervalFromScaled (547506179765443767/500000000000000000:ℚ) (11431442117845,11433784001298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22516057851838,22603250123154), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440)⟩,⟨powerIntervalFromScaled (351818356085410337/500000000000000000:ℚ) (5951922884956,5956646174866), powerIntervalFromScaled (425884794851393767/500000000000000000:ℚ) (7891184414361,7894042199820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (28780402126703,28925643758043), powerIntervalFromScaled (6747/4000:ℚ) (29978266049603,30135403907165)⟩,⟨powerIntervalFromScaled (665035569828660337/500000000000000000:ℚ) (15225912838640,15235717221899), powerIntervalFromScaled (755225582287643767/500000000000000000:ℚ) (18365018695661,18382119606379)⟩⟩]))

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (25863716610202,25981015856721), powerIntervalFromScaled (10309053917/6424368000:ℚ) (26997008403835,27124986189233)⟩,⟨powerIntervalFromScaled (496528864628278021/500000000000000000:ℚ) (9897688459616,9897844073690), powerIntervalFromScaled (583250119008365257/500000000000000000:ℚ) (12548268536081,12552630688717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563)⟩,⟨powerIntervalFromScaled (376002765728378021/500000000000000000:ℚ) (6565664258000,6569888795191), powerIntervalFromScaled (452716959874865257/500000000000000000:ℚ) (8635994563717,8637930931012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (29978266049603,30135403907165), powerIntervalFromScaled (27507/16000:ℚ) (31201740032594,31371266096422)⟩,⟨powerIntervalFromScaled (702256336598328021/500000000000000000:ℚ) (16498445928781,16511098856587), powerIntervalFromScaled (795564114367815257/500000000000000000:ℚ) (19828965318343,19849760306232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (26997008403835,27124986189233), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28155782826932,28294915731084)⟩,⟨powerIntervalFromScaled (529301554432988767/500000000000000000:ℚ) (10875645531941,10877043433501), powerIntervalFromScaled (247626957453507513/200000000000000000:ℚ) (13700416419816,13707022597311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105)⟩,⟨powerIntervalFromScaled (399969493503638767/500000000000000000:ℚ) (7192725153840,7196349535022), powerIntervalFromScaled (191738591873927513/200000000000000000:ℚ) (9396270448267,9397165043428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31201740032594,31371266096422), powerIntervalFromScaled (14013/8000:ℚ) (32450872907369,32633285077745)⟩,⟨powerIntervalFromScaled (739538135870938767/500000000000000000:ℚ) (17805526540220,17821262216895), powerIntervalFromScaled (334394344386727513/200000000000000000:ℚ) (21331658793229,21356418241313)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28155782826932,28294915731084), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29340090931288,29490861695194)⟩,⟨powerIntervalFromScaled (1124246434324379063/1000000000000000000:ℚ) (11884105650448,11887247078823), powerIntervalFromScaled (1309908543639616347/1000000000000000000:ℚ) (14886939306416,14896011892134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048)⟩,⟨powerIntervalFromScaled (847429523026479063/1000000000000000000:ℚ) (7831901274732,7834827915918), powerIntervalFromScaled (1011537730825016347/1000000000000000000:ℚ) (10170522510459,10170785824562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (32450872907369,32633285077745), powerIntervalFromScaled (5709/3200:ℚ) (33725712683242,33921514691144)⟩,⟨powerIntervalFromScaled (1553755442368079063/1000000000000000000:ℚ) (19146321477434,19165372480858), powerIntervalFromScaled (1752973843234616347/1000000000000000000:ℚ) (22872246232949,22901238875867)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29340090931288,29490861695194), powerIntervalFromScaled (21660060019/12848736000:ℚ) (29941835819930,30098608440110)⟩,⟨powerIntervalFromScaled (1216637888265417981/1000000000000000000:ℚ) (13351257138578,13357166964263), powerIntervalFromScaled (165048413230510229/125000000000000000:ℚ) (15062801991834,15072252779525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048), powerIntervalFromScaled (10975781269/6852659200:ℚ) (26891204202636,27018175209305)⟩,⟨powerIntervalFromScaled (921125972929017981/1000000000000000000:ℚ) (8857845262226,8859487813616), powerIntervalFromScaled (126542997845447729/125000000000000000:ℚ) (10182473170512,10182755103615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (33725712683242,33921514691144), powerIntervalFromScaled (57609/32000:ℚ) (34372787444227,34575475068348)⟩,⟨powerIntervalFromScaled (1655200063460817981/1000000000000000000:ℚ) (21017018558587,21040934063570), powerIntervalFromScaled (221009246083485229/125000000000000000:ℚ) (23163234937738,23193045380160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (21660060019/12848736000:ℚ) (29941835819930,30098608440110), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30549982866195,30712880294204)⟩,⟨powerIntervalFromScaled (1250156380092833111/1000000000000000000:ℚ) (13896934350238,13903938483785), powerIntervalFromScaled (1355734572205545817/1000000000000000000:ℚ) (15660899233084,15671659623483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (26891204202636,27018175209305), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520)⟩,⟨powerIntervalFromScaled (945093218363433111/1000000000000000000:ℚ) (9200171164376,9201343772211), powerIntervalFromScaled (1037879816337145817/1000000000000000000:ℚ) (10563302197308,10564188588626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (34372787444227,34575475068348), powerIntervalFromScaled (3633/2000:ℚ) (35026306575853,35236007896370)⟩,⟨powerIntervalFromScaled (1693251542522533111/1000000000000000000:ℚ) (21733030303327,21758876657706), powerIntervalFromScaled (1808047332422145817/1000000000000000000:ℚ) (23939229741796,23971248308490)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30549982866195,30712880294204), powerIntervalFromScaled (22076840893/12848736000:ℚ) (31164538203149,31333684133737)⟩,⟨powerIntervalFromScaled (1283697147447377361/1000000000000000000:ℚ) (14449959859357,14458106581255), powerIntervalFromScaled (139111175512007577/100000000000000000:ℚ) (16266949035780,16279072198646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520), powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081)⟩,⟨powerIntervalFromScaled (968946692411877361/1000000000000000000:ℚ) (9545001919309,9545681482187), powerIntervalFromScaled (106330646325447577/100000000000000000:ℚ) (10946941367416,10948457969921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35026306575853,35236007896370), powerIntervalFromScaled (58647/32000:ℚ) (35686275860524,35903119662564)⟩,⟨powerIntervalFromScaled (1731329518413177361/1000000000000000000:ℚ) (22457215716246,22485051804081), powerIntervalFromScaled (184805530800277577/100000000000000000:ℚ) (24724081182819,24758372366959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (31164538203149,31333684133737), powerIntervalFromScaled (2228523133/1284873600:ℚ) (31785507911480,31961026776897)⟩,⟨powerIntervalFromScaled (1317259528091282837/1000000000000000000:ℚ) (15010239700119,15019577118044), powerIntervalFromScaled (1426518091195504847/1000000000000000000:ℚ) (16880856570887,16894395505876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246)⟩,⟨powerIntervalFromScaled (992685571910382837/1000000000000000000:ℚ) (9892213391541,9892377287738), powerIntervalFromScaled (1088622981230404847/1000000000000000000:ℚ) (11333263478998,11335435539853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (35686275860524,35903119662564), powerIntervalFromScaled (29583/16000:ℚ) (36352701034367,36576816802932)⟩,⟨powerIntervalFromScaled (1769433293828782837/1000000000000000000:ℚ) (23189487952039,23219372453474), powerIntervalFromScaled (1888097093799004847/1000000000000000000:ℚ) (25517700675245,25554328770832)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (31785507911480,31961026776897), powerIntervalFromScaled (22493621767/12848736000:ℚ) (32412898020433,32594914984829)⟩,⟨powerIntervalFromScaled (1350842877768344283/1000000000000000000:ℚ) (15577683094947,15588259143855), powerIntervalFromScaled (365488209472778119/250000000000000000:ℚ) (17502530096047,17517537632662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246), powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820)⟩,⟨powerIntervalFromScaled (1016309053294144283/1000000000000000000:ℚ) (10241310999461,10241684914433), powerIntervalFromScaled (278457112647553119/250000000000000000:ℚ) (11722144696608,11724996959506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (36352701034367,36576816802932), powerIntervalFromScaled (11937/6400:ℚ) (37025587787997,37257105702984)⟩,⟨powerIntervalFromScaled (1807562190057044283/1000000000000000000:ℚ) (23929762577903,23961753970079), powerIntervalFromScaled (482042977426653119/250000000000000000:ℚ) (26320002019027,26359031121518)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (32412898020433,32594914984829), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33046714508725,33235355462639)⟩,⟨powerIntervalFromScaled (13844465694235721/10000000000000000:ℚ) (16152202259838,16164064702167), powerIntervalFromScaled (2924639204303597/1953125000000000:ℚ) (18131880773229,18148409570871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800)⟩,⟨powerIntervalFromScaled (10398163517832721/10000000000000000:ℚ) (10592365699014,10593299094959), powerIntervalFromScaled (35591311666235677/31250000000000000:ℚ) (12113464368664,12117021076281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37025587787997,37257105702984), powerIntervalFromScaled (15051/8000:ℚ) (37704941767282,37943992698571)⟩,⟨powerIntervalFromScaled (18457155461799721/10000000000000000:ℚ) (24677957451153,24712114009146), powerIntervalFromScaled (15377179657786263/7812500000000000:ℚ) (27130901281442,27172395288419)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33046714508725,33235355462639), powerIntervalFromScaled (9122482969/5139494400:ℚ) (33366034499872,33558034883013)⟩,⟨powerIntervalFromScaled (358256760847088119/250000000000000000:ℚ) (16994508067473,17008312898190), powerIntervalFromScaled (750236347035113171/500000000000000000:ℚ) (18186474638435,18203136997288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800), powerIntervalFromScaled (69117757721/41115955200:ℚ) (29765723172497,29920733156800)⟩,⟨powerIntervalFromScaled (269540937884013119/250000000000000000:ℚ) (11173136853544,11175034742486), powerIntervalFromScaled (568371260724463171/500000000000000000:ℚ) (12079313436379,12082807884784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (37704941767282,37943992698571), powerIntervalFromScaled (120927/64000:ℚ) (38047045718824,38289912448764)⟩,⟨powerIntervalFromScaled (474712442311013119/250000000000000000:ℚ) (25732185612178,25769451841746), powerIntervalFromScaled (986830225322663171/500000000000000000:ℚ) (27240306065722,27282135507065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (9122482969/5139494400:ℚ) (33366034499872,33558034883013), powerIntervalFromScaled (22910402641/12848736000:ℚ) (33686963305423,33882354860374)⟩,⟨powerIntervalFromScaled (1450001991583133883/1000000000000000000:ℚ) (17292054976866,17306561444634), powerIntervalFromScaled (1518063170040524631/1000000000000000000:ℚ) (18501596329098,18519034510895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (29765723172497,29920733156800), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014)⟩,⟨powerIntervalFromScaled (1089970858845633883/1000000000000000000:ℚ) (11353952181645,11356159920277), powerIntervalFromScaled (1149061150404524631/1000000000000000000:ℚ) (12272747149199,12276596183091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (38047045718824,38289912448764), powerIntervalFromScaled (60723/32000:ℚ) (38390768574075,38637484076694)⟩,⟨powerIntervalFromScaled (1918103113478333883/1000000000000000000:ℚ) (26117673352997,26156093369320), powerIntervalFromScaled (1993576091672524631/1000000000000000000:ℚ) (27646419327173,27689499789958)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (33686963305423,33882354860374), powerIntervalFromScaled (46029195719/25697472000:ℚ) (34009501658897,34208316217531)⟩,⟨powerIntervalFromScaled (733490898669955489/500000000000000000:ℚ) (17591343229216,17606563367513), powerIntervalFromScaled (61426402183940467/40000000000000000:ℚ) (18818569110511,18836795983827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30304806478671,30465227599683)⟩,⟨powerIntervalFromScaled (550874297789255489/500000000000000000:ℚ) (11535244946139,11537767786889), powerIntervalFromScaled (46454047712548467/40000000000000000:ℚ) (12466713881881,12470923174564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (38390768574075,38637484076694), powerIntervalFromScaled (24393/12800:ℚ) (38736111026507,38986708360734)⟩,⟨powerIntervalFromScaled (968681162102555489/500000000000000000:ℚ) (26505117627490,26544706091276), powerIntervalFromScaled (80539970756752467/40000000000000000:ℚ) (28054614705939,28098961837313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (46029195719/25697472000:ℚ) (34009501658897,34208316217531), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34333650290815,34535919773968)⟩,⟨powerIntervalFromScaled (370991596859346119/250000000000000000:ℚ) (17892362826316,17908308646915), powerIntervalFromScaled (1553263265146264969/1000000000000000000:ℚ) (19137382876974,19156411289463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30304806478671,30465227599683), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739)⟩,⟨powerIntervalFromScaled (278374217353696119/250000000000000000:ℚ) (11717001585198,11719844721555), powerIntervalFromScaled (1173612544723364969/1000000000000000000:ℚ) (12661199682805,12665774846575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (38736111026507,38986708360734), powerIntervalFromScaled (30621/16000:ℚ) (39083073766930,39337586076303)⟩,⟨powerIntervalFromScaled (489156831049596119/250000000000000000:ℚ) (26894508905430,26935280452238), powerIntervalFromScaled (2033429895379764969/1000000000000000000:ℚ) (28464882526014,28510511948908)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34333650290815,34535919773968), powerIntervalFromScaled (46445976593/25697472000:ℚ) (34659409928729,34865166345875)⟩,⟨powerIntervalFromScaled (300191137916434239/200000000000000000:ℚ) (18195103918773,18211787411779), powerIntervalFromScaled (49089772504132619/31250000000000000:ℚ) (19458027669807,19477870448219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739), powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823)⟩,⟨powerIntervalFromScaled (225043117810734239/200000000000000000:ℚ) (11899208702953,11902377269651), powerIntervalFromScaled (37057659478970119/31250000000000000:ℚ) (12856190764833,12861137351157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (39083073766930,39337586076303), powerIntervalFromScaled (123003/64000:ℚ) (39431657483514,39690117995888)⟩,⟨powerIntervalFromScaled (395179607438734239/200000000000000000:ℚ) (27285837775309,27327807015610), powerIntervalFromScaled (16041936602605811/7812500000000000:ℚ) (28877213229644,28924140542823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (46445976593/25697472000:ℚ) (34659409928729,34865166345875), powerIntervalFromScaled (4665436703/2569747200:ℚ) (34986781297244,35196056746174)⟩,⟨powerIntervalFromScaled (379487408097625871/250000000000000000:ℚ) (18499556801930,18516989935814), powerIntervalFromScaled (1588488339029756721/1000000000000000000:ℚ) (19780493673366,19801163623568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305)⟩,⟨powerIntervalFromScaled (284226166048625871/250000000000000000:ℚ) (12081853065393,12085352138603), powerIntervalFromScaled (1198048766942856721/1000000000000000000:ℚ) (13051673501326,13056997001009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (39431657483514,39690117995888), powerIntervalFromScaled (61761/32000:ℚ) (39781862861809,40044304889068)⟩,⟨powerIntervalFromScaled (498793596967250871/250000000000000000:ℚ) (27679094941585,27722276460827), powerIntervalFromScaled (2073313153319156721/1000000000000000000:ℚ) (29291597374611,29339838152719)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (34986781297244,35196056746174), powerIntervalFromScaled (46862757467/25697472000:ℚ) (35315765118046,35528591784547)⟩,⟨powerIntervalFromScaled (767474072684557941/500000000000000000:ℚ) (18805711911917,18823906633552), powerIntervalFromScaled (6424440169264771/4000000000000000:ℚ) (20104771211213,20126281118213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31398188775685,31569725711301)⟩,⟨powerIntervalFromScaled (574282002758357941/500000000000000000:ℚ) (12264921596410,12268756193922), powerIntervalFromScaled (4840893739966371/4000000000000000:ℚ) (13247634422295,13253340265659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (39781862861809,40044304889068), powerIntervalFromScaled (124041/64000:ℚ) (40133690584765,40400147522537)⟩,⟨powerIntervalFromScaled (1007228150912807941/500000000000000000:ℚ) (28074271222008,28118679580682), powerIntervalFromScaled (8373062464460771/4000000000000000:ℚ) (29708025631608,29757595425219)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (46862757467/25697472000:ℚ) (35315765118046,35528591784547), powerIntervalFromScaled (367743343/200761500:ℚ) (35646362109926,35862772267464)⟩,⟨powerIntervalFromScaled (1551951158897408391/1000000000000000000:ℚ) (19113559821872,19132528056571), powerIntervalFromScaled (25370902366453783/15625000000000000:ℚ) (20430850742435,20453213370405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31398188775685,31569725711301), powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688)⟩,⟨powerIntervalFromScaled (1160193524661308391/1000000000000000000:ℚ) (12448401374002,12452576455415), powerIntervalFromScaled (19099515749616283/15625000000000000:ℚ) (13444060210704,13450153767762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (40133690584765,40400147522537), powerIntervalFromScaled (1557/800:ℚ) (40487141332758,40757646660129)⟩,⟨powerIntervalFromScaled (2033743705569308391/1000000000000000000:ℚ) (28471357545027,28517007278733), powerIntervalFromScaled (66038287209985691/31250000000000000:ℚ) (30126488781704,30177403117368)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (35646362109926,35862772267464), powerIntervalFromScaled (47279538341/25697472000:ℚ) (35978572988803,36198598998209)⟩,⟨powerIntervalFromScaled (392239651052725321/250000000000000000:ℚ) (19423091238310,19442844889868), powerIntervalFromScaled (1641371388865716861/1000000000000000000:ℚ) (20758722858085,20781950950387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688), powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127)⟩,⟨powerIntervalFromScaled (292948283553250321/250000000000000000:ℚ) (12632279626619,12636800093536), powerIntervalFromScaled (1234485387457516861/1000000000000000000:ℚ) (13640937698905,13647424279545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (40487141332758,40757646660129), powerIntervalFromScaled (125079/64000:ℚ) (40842215783603,41116803062838)⟩,⟨powerIntervalFromScaled (513259131623525321/250000000000000000:ℚ) (28870344947328,28917250566842), powerIntervalFromScaled (2133191795328616861/1000000000000000000:ℚ) (30546977713864,30599252094158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (35978572988803,36198598998209), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36312398467750,36536072776908)⟩,⟨powerIntervalFromScaled (1585970413383011147/1000000000000000000:ℚ) (19734296997601,19754847948333), powerIntervalFromScaled (414752719481287579/250000000000000000:ℚ) (21088378277782,21112484556996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079)⟩,⟨powerIntervalFromScaled (1183362747681611147/1000000000000000000:ℚ) (12816543729635,12821414425853), powerIntervalFromScaled (311643119010562579/250000000000000000:ℚ) (13838253865220,13845138719379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (40842215783603,41116803062838), powerIntervalFromScaled (62799/32000:ℚ) (41198914612580,41477617488840)⟩,⟨powerIntervalFromScaled (2072334692863011147/1000000000000000000:ℚ) (29271224571378,29319400562715), powerIntervalFromScaled (538291337279587579/250000000000000000:ℚ) (30969483422580,31023133326156)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36312398467750,36536072776908), powerIntervalFromScaled (9539263843/5139494400:ℚ) (36647839257016,36875194400553)⟩,⟨powerIntervalFromScaled (801493259654973073/500000000000000000:ℚ) (20047168062620,20068528173403), powerIntervalFromScaled (838328071464329091/500000000000000000:ℚ) (21419807846407,21444805014355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817)⟩,⟨powerIntervalFromScaled (597451139742873073/500000000000000000:ℚ) (13001181201970,13006406913671), powerIntervalFromScaled (629315088677529091/500000000000000000:ℚ) (14035995830618,14043284148468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (41198914612580,41477617488840), powerIntervalFromScaled (126117/64000:ℚ) (41557238492452,41840090693519)⟩,⟨powerIntervalFromScaled (1045819066896473073/500000000000000000:ℚ) (29673987663116,29723448487597), powerIntervalFromScaled (1086572886112629091/500000000000000000:ℚ) (31393997005561,31449037887199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (36647839257016,36875194400553), powerIntervalFromScaled (11976177413/6424368000:ℚ) (36984896064052,37215964663031)⟩,⟨powerIntervalFromScaled (1620006855693509759/1000000000000000000:ℚ) (20361695519472,20383876629789), powerIntervalFromScaled (52947097158822331/31250000000000000:ℚ) (21753002530938,21778903268721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452)⟩,⟨powerIntervalFromScaled (1206411644935309759/1000000000000000000:ℚ) (13186179702809,13191765158761), powerIntervalFromScaled (9927018718940739/7812500000000000:ℚ) (14234150855544,14241847767670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (41557238492452,41840090693519), powerIntervalFromScaled (31659/16000:ℚ) (41917188093482,42204223429483)⟩,⟨powerIntervalFromScaled (2110946779237109759/1000000000000000000:ℚ) (30078625569665,30129385663983), powerIntervalFromScaled (68535405803984831/31250000000000000:ℚ) (31820509661489,31876956952144)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (233/256:ℚ) (8198505013039,8206226636890)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (36984896064052,37215964663031), powerIntervalFromScaled (96017809741/51394944000:ℚ) (37154030694551,37386968281079)⟩,⟨powerIntervalFromScaled (164539163478975159/100000000000000000:ℚ) (20833708171793,20857135319928), powerIntervalFromScaled (1694822095076153687/1000000000000000000:ℚ) (21762748649863,21788675936076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452), powerIntervalFromScaled (48352766131/27410636800:ℚ) (32934768682499,33122235409800)⟩,⟨powerIntervalFromScaled (122625103797865159/100000000000000000:ℚ) (13507038588560,13513257390322), powerIntervalFromScaled (1268348807948253687/1000000000000000000:ℚ) (14196033035299,14203651018136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (41917188093482,42204223429483), powerIntervalFromScaled (253791/128000:ℚ) (42097772748212,42386912356135)⟩,⟨powerIntervalFromScaled (213862083773275159/100000000000000000:ℚ) (30661634887821,30714281667386), powerIntervalFromScaled (2194816502581753687/1000000000000000000:ℚ) (31856519116492,31913085550626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8198505013039,8206226636890), powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847)⟩ ![
    ⟨⟨powerIntervalFromScaled (96017809741/51394944000:ℚ) (37154030694551,37386968281079), powerIntervalFromScaled (48113100089/25697472000:ℚ) (37323569593530,37558384355147)⟩,⟨powerIntervalFromScaled (1653944820076572657/1000000000000000000:ℚ) (20993530429498,21017383222242), powerIntervalFromScaled (1703611223699305009/1000000000000000000:ℚ) (21929299274935,21955681278351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (32934768682499,33122235409800), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940)⟩,⟨powerIntervalFromScaled (1232018618871372657/1000000000000000000:ℚ) (13600780921739,13607186982027), powerIntervalFromScaled (1274304558878605009/1000000000000000000:ℚ) (14294394579765,14302216555753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (42097772748212,42386912356135), powerIntervalFromScaled (25431/12800:ℚ) (42278764083459,42570016446591)⟩,⟨powerIntervalFromScaled (2148319025442672657/1000000000000000000:ℚ) (30866796499809,30920111273379), powerIntervalFromScaled (2204774432843705009/1000000000000000000:ℚ) (32069781086177,32127054413648)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847), powerIntervalFromScaled (235/256:ℚ) (8347700569048,8354848585733)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (37323569593530,37558384355147), powerIntervalFromScaled (19286918123/10278988800:ℚ) (37493512848642,37730212983610)⟩,⟨powerIntervalFromScaled (1662499039188475323/1000000000000000000:ℚ) (21153764265063,21178045673732), powerIntervalFromScaled (428100430499343337/250000000000000000:ℚ) (22096283679135,22123123533773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940), powerIntervalFromScaled (145651583867/82231910400:ℚ) (33218280407846,33408724496782)⟩,⟨powerIntervalFromScaled (1237778622982075323/1000000000000000000:ℚ) (13694607912552,13701202393106), powerIntervalFromScaled (320063218328643337/250000000000000000:ℚ) (14392851015976,14400878221924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (42278764083459,42570016446591), powerIntervalFromScaled (254829/128000:ℚ) (42460162182312,42753535794157)⟩,⟨powerIntervalFromScaled (2158018488181375323/1000000000000000000:ℚ) (31072424582507,31126410970802), powerIntervalFromScaled (553683500763018337/250000000000000000:ℚ) (32283535275225,32341519313797)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8347700569048,8354848585733), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (19286918123/10278988800:ℚ) (37493512848642,37730212983610), powerIntervalFromScaled (24160745263/12848736000:ℚ) (37663860547371,37902454264651)⟩,⟨powerIntervalFromScaled (835527142044202063/500000000000000000:ℚ) (21314408606281,21339121599514), powerIntervalFromScaled (215149197624265761/125000000000000000:ℚ) (22263700778941,22291001616258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (33218280407846,33408724496782), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107)⟩,⟨powerIntervalFromScaled (621765520004402063/500000000000000000:ℚ) (13788518065172,13795302120593), powerIntervalFromScaled (160774217467465761/125000000000000000:ℚ) (14491400805280,14499634470655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (42460162182312,42753535794157), powerIntervalFromScaled (63837/32000:ℚ) (42641967127710,42937470491969)⟩,⟨powerIntervalFromScaled (1083859608727702063/500000000000000000:ℚ) (31278518088047,31333179708714), powerIntervalFromScaled (278086900465740761/125000000000000000:ℚ) (32497780622448,32556479186942)⟩⟩]))

private theorem firstRRRRLRLChecked : firstRRRRLRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (237/256:ℚ) (8498312232832,8504868429715)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (37663860547371,37902454264651), powerIntervalFromScaled (96851371489/51394944000:ℚ) (37834612777030,38075108296265)⟩,⟨powerIntervalFromScaled (335922109357313833/200000000000000000:ℚ) (21475462387935,21500609931704), powerIntervalFromScaled (1729986791766026159/1000000000000000000:ℚ) (22431549497797,22459314446685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107), powerIntervalFromScaled (8602639373/4837171200:ℚ) (33503065302263,33696511845561)⟩,⟨powerIntervalFromScaled (249855171940353833/200000000000000000:ℚ) (13882509891822,13889484669579), powerIntervalFromScaled (1292127146695626159/1000000000000000000:ℚ) (14590042417062,14598483764004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (42641967127710,42937470491969), powerIntervalFromScaled (255867/128000:ℚ) (42824179002436,43121820632996)⟩,⟨powerIntervalFromScaled (435484240964093833/200000000000000000:ℚ) (31485075974392,31540416442017), powerIntervalFromScaled (2234658025439126159/1000000000000000000:ℚ) (32712516072486,32771932974781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8498312232832,8504868429715), powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102)⟩ ![
    ⟨⟨powerIntervalFromScaled (96851371489/51394944000:ℚ) (37834612777030,38075108296265), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38005769624763,38248175176260)⟩,⟨powerIntervalFromScaled (844083909670010281/500000000000000000:ℚ) (21636924551718,21662509609324), powerIntervalFromScaled (6792114630631907/3906250000000000:ℚ) (22599828766020,22628060952813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (33503065302263,33696511845561), powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662)⟩,⟨powerIntervalFromScaled (627506535931660281/500000000000000000:ℚ) (13976581912690,13983748553135), powerIntervalFromScaled (20282079418468253/15625000000000000:ℚ) (14688774328673,14697424572004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (42824179002436,43121820632996), powerIntervalFromScaled (128193/64000:ℚ) (43006797889124,43306586310037)⟩,⟨powerIntervalFromScaled (1093562220940310281/500000000000000000:ℚ) (31692097205275,31748120131380), powerIntervalFromScaled (70144451838108381/31250000000000000:ℚ) (32927740575741,32987879624777)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102), powerIntervalFromScaled (239/256:ℚ) (8650341325127,8656287354013)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38005769624763,38248175176260), powerIntervalFromScaled (97268152363/51394944000:ℚ) (38177331177547,38421655002256)⟩,⟨powerIntervalFromScaled (1696726093851608003/1000000000000000000:ℚ) (21798794046134,21824819578214), powerIntervalFromScaled (1747577233201276367/1000000000000000000:ℚ) (22768537520716,22797240069191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662), powerIntervalFromScaled (9789210321/5482127360:ℚ) (33789123883407,33985598036793)⟩,⟨powerIntervalFromScaled (1260742666346808003/1000000000000000000:ℚ) (14070732655838,14078092292218), powerIntervalFromScaled (1303971536654976367/1000000000000000000:ℚ) (14787595025326,14796455372564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (43006797889124,43306586310037), powerIntervalFromScaled (51381/25600:ℚ) (43189823870258,43491767615725)⟩,⟨powerIntervalFromScaled (2196828920287708003/1000000000000000000:ℚ) (31899580750130,31956289743181), powerIntervalFromScaled (2254588494548176367/1000000000000000000:ℚ) (33143453088313,33204318090097)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8650341325127,8656287354013), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (97268152363/51394944000:ℚ) (38177331177547,38421655002256), powerIntervalFromScaled (243691357/128487360:ℚ) (38349297522188,38595547871687)⟩,⟨powerIntervalFromScaled (1705285362470744583/1000000000000000000:ℚ) (21961069826438,21987538790968), powerIntervalFromScaled (1756374446275453337/1000000000000000000:ℚ) (22937674705700,22966850737075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (33789123883407,33985598036793), powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210)⟩,⟨powerIntervalFromScaled (1266464633056744583/1000000000000000000:ℚ) (14164960657123,14172514415592), powerIntervalFromScaled (1309882497027753337/1000000000000000000:ℚ) (14886503000030,14895574651398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (43189823870258,43491767615725), powerIntervalFromScaled (16089/8000:ℚ) (43373257028170,43677364642525)⟩,⟨powerIntervalFromScaled (2206534631741844583/1000000000000000000:ℚ) (32107525584056,32164924249467), powerIntervalFromScaled (2264556123359253337/1000000000000000000:ℚ) (33359652571940,33421247329547)⟩⟩]))

private theorem firstRRRRLRRChecked : firstRRRRLRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split firstRRRRLRL firstRRRRLRR

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRRLRLChecked firstRRRRLRRChecked

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (241/256:ℚ) (8803789156788,8809106534839)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38349297522188,38595547871687), powerIntervalFromScaled (97684933237/51394944000:ℚ) (38521668745328,38769853881801)⟩,⟨powerIntervalFromScaled (1713845617391540809/1000000000000000000:ℚ) (22123750854529,22150666206824), powerIntervalFromScaled (176517297594595469/100000000000000000:ℚ) (23107239271415,23136891904358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210), powerIntervalFromScaled (147431440289/82231910400:ℚ) (34076456667046,34275983649039)⟩,⟨powerIntervalFromScaled (1272178961947940809/1000000000000000000:ℚ) (14259264460113,14267013459748), powerIntervalFromScaled (131578595266975469/100000000000000000:ℚ) (14985496753505,14994780901944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (43373257028170,43677364642525), powerIntervalFromScaled (257943/128000:ℚ) (43557097445043,43863377482737)⟩,⟨powerIntervalFromScaled (2216241567989740809/1000000000000000000:ℚ) (32315930687731,32374022627866), powerIntervalFromScaled (227452533603955469/100000000000000000:ℚ) (33576337993954,33638666307531)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8803789156788,8809106534839), powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599)⟩ ![
    ⟨⟨powerIntervalFromScaled (97684933237/51394944000:ℚ) (38521668745328,38769853881801), powerIntervalFromScaled (48946661837/25697472000:ℚ) (38694444933440,38944573129663)⟩,⟨powerIntervalFromScaled (1722406850853617369/1000000000000000000:ℚ) (22286836098892,22314200791611), powerIntervalFromScaled (443493203386118507/250000000000000000:ℚ) (23277230174857,23307362525482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (34076456667046,34275983649039), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276)⟩,⟨powerIntervalFromScaled (1277885643025417369/1000000000000000000:ℚ) (14353642616012,14361587968819), powerIntervalFromScaled (330420473101443507/250000000000000000:ℚ) (15084574794096,15094072625277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (43557097445043,43863377482737), powerIntervalFromScaled (129231/64000:ℚ) (43741345202913,44049806228495)⟩,⟨powerIntervalFromScaled (2225949720825117369/1000000000000000000:ℚ) (32524795047370,32583583861549), powerIntervalFromScaled (571124030856918507/250000000000000000:ℚ) (33793508327204,33856573993972)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599), powerIntervalFromScaled (243/256:ℚ) (8958657028945,8963327139579)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (38694444933440,38944573129663), powerIntervalFromScaled (98101714111/51394944000:ℚ) (38867626172832,39119705712150)⟩,⟨powerIntervalFromScaled (1730969055140815749/1000000000000000000:ℚ) (22450324534502,22478141517653), powerIntervalFromScaled (89138697522595233/50000000000000000:ℚ) (23447646379484,23478261561356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276), powerIntervalFromScaled (148024725763/82231910400:ℚ) (34365064167078,34567669258787)⟩,⟨powerIntervalFromScaled (1283584666343515749/1000000000000000000:ℚ) (14448093683570,14456236494502), powerIntervalFromScaled (66378515255780233/50000000000000000:ℚ) (15183735637696,15193448330032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (43741345202913,44049806228495), powerIntervalFromScaled (258981/128000:ℚ) (43926000383664,44236650971768)⟩,⟨powerIntervalFromScaled (2235659082088115749/1000000000000000000:ℚ) (32734117654668,32793606939171), powerIntervalFromScaled (114723423820685233/50000000000000000:ℚ) (34011162550011,34074969364270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8958657028945,8963327139579), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (98101714111/51394944000:ℚ) (38867626172832,39119705712150), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39041212549647,39295251725960)⟩,⟨powerIntervalFromScaled (869766111290629963/500000000000000000:ℚ) (22614215142760,22642487363700), powerIntervalFromScaled (358315275619780259/200000000000000000:ℚ) (23618486855158,23649587979296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (34365064167078,34567669258787), powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312)⟩,⟨powerIntervalFromScaled (644638011002929963/500000000000000000:ℚ) (14542616229016,14550957595982), powerIntervalFromScaled (266690235946820259/200000000000000000:ℚ) (15282977807680,15292906532337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (43926000383664,44236650971768), powerIntervalFromScaled (519/256:ℚ) (44111063069035,44423911804362)⟩,⟨powerIntervalFromScaled (1122684821832229963/500000000000000000:ℚ) (32943897506732,33004090854804), powerIntervalFromScaled (460888477187820259/200000000000000000:ℚ) (34229299646115,34293851399246)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (245/256:ℚ) (9114946233150,9118950326932)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39041212549647,39295251725960), powerIntervalFromScaled (19703698997/10278988800:ℚ) (39215204149864,39471211267605)⟩,⟨powerIntervalFromScaled (437024086386726323/250000000000000000:ℚ) (22778506911411,22807237314849), powerIntervalFromScaled (180038008796427789/100000000000000000:ℚ) (23789750578056,23821340752933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312), powerIntervalFromScaled (49539337079/27410636800:ℚ) (34654946895541,34860655440461)⟩,⟨powerIntervalFromScaled (323739925041176323/250000000000000000:ℚ) (14637208825972,14645749839853), powerIntervalFromScaled (133932450524987789/100000000000000000:ℚ) (15382299834813,15392445755723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (44111063069035,44423911804362), powerIntervalFromScaled (260019/128000:ℚ) (44296533340616,44611588817917)⟩,⟨powerIntervalFromScaled (563770349371426323/250000000000000000:ℚ) (33154133606044,33215034607895), powerIntervalFromScaled (231441784299547789/100000000000000000:ℚ) (34447918604607,34513219085075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9114946233150,9118950326932), powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839)⟩ ![
    ⟨⟨powerIntervalFromScaled (19703698997/10278988800:ℚ) (39215204149864,39471211267605), powerIntervalFromScaled (49363442711/25697472000:ℚ) (39389601059296,39647584433417)⟩,⟨powerIntervalFromScaled (1756661416453074809/1000000000000000000:ℚ) (22943198834472,22972390362473), powerIntervalFromScaled (36183701431512153/20000000000000000:ℚ) (23961436530607,23993518862154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (34654946895541,34860655440461), powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719)⟩,⟨powerIntervalFromScaled (1300635691020774809/1000000000000000000:ℚ) (14731870055388,14740611800047), powerIntervalFromScaled (26903805414116153/20000000000000000:ℚ) (15481700257194,15492064531065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (44296533340616,44611588817917), powerIntervalFromScaled (130269/64000:ℚ) (44482411279852,44799682103912)⟩,⟨powerIntervalFromScaled (2264794335528274809/1000000000000000000:ℚ) (33364824960389,33426437203204), powerIntervalFromScaled (46487896772502153/20000000000000000:ℚ) (34667018419893,34733071413252)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839), powerIntervalFromScaled (247/256:ℚ) (9272658051531,9275977247044)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (39389601059296,39647584433417), powerIntervalFromScaled (98935275859/51394944000:ℚ) (39564403363596,39824371319547)⟩,⟨powerIntervalFromScaled (441306856939423791/250000000000000000:ℚ) (23108289912148,23137945504137), powerIntervalFromScaled (9089956602538849/5000000000000000:ℚ) (24133543701404,24166121293011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719), powerIntervalFromScaled (149211296711/82231910400:ℚ) (34946105362630,35154942766442)⟩,⟨powerIntervalFromScaled (326575996205573791/250000000000000000:ℚ) (14826598505455,14835542057751), powerIntervalFromScaled (6755242325986349/5000000000000000:ℚ) (15581177620159,15591761396489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (44482411279852,44799682103912), powerIntervalFromScaled (261057/128000:ℚ) (44668696968041,44988191753664)⟩,⟨powerIntervalFromScaled (568627112453323791/250000000000000000:ℚ) (33575970582811,33638297650751), powerIntervalFromScaled (11671866819597349/5000000000000000:ℚ) (34886598091621,34953407380514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9272658051531,9275977247044), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (98935275859/51394944000:ℚ) (39564403363596,39824371319547), powerIntervalFromScaled (12392958287/6424368000:ℚ) (39739611148252,40001572021963)⟩,⟨powerIntervalFromScaled (1773794371961671231/1000000000000000000:ℚ) (23273779150778,23303901743541), powerIntervalFromScaled (1826798826383200661/1000000000000000000:ℚ) (24306071085148,24339147037666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (34946105362630,35154942766442), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860)⟩,⟨powerIntervalFromScaled (1311964571865071231/1000000000000000000:ℚ) (14921392771543,14930539201340), powerIntervalFromScaled (1356899077872900661/1000000000000000000:ℚ) (15680730476230,15691534897317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (44668696968041,44988191753664), powerIntervalFromScaled (32697/16000:ℚ) (44855390486334,45177117858327)⟩,⟨powerIntervalFromScaled (2284223732406171231/1000000000000000000:ℚ) (33787569491560,33850614965763), powerIntervalFromScaled (2344353410019600661/1000000000000000000:ℚ) (35106656624643,35174225988809)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (249/256:ℚ) (9431793756931,9434409041644)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (39739611148252,40001572021963), powerIntervalFromScaled (99352056733/51394944000:ℚ) (39915224498591,40179186636457)⟩,⟨powerIntervalFromScaled (445590560402011941/250000000000000000:ℚ) (23439665562754,23470258090444), powerIntervalFromScaled (1835607580871578729/1000000000000000000:ℚ) (24479017682575,24512595094319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860), powerIntervalFromScaled (29960916437/16446382080:ℚ) (35238540076712,35450531807077)⟩,⟨powerIntervalFromScaled (329404360623111941/250000000000000000:ℚ) (15016251456131,15025601826317), powerIntervalFromScaled (1362742097933578729/1000000000000000000:ℚ) (15780357385035,15791383585990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (44855390486334,45177117858327), powerIntervalFromScaled (52419/25600:ℚ) (45042491915738,45366460508893)⟩,⟨powerIntervalFromScaled (573485043854061941/250000000000000000:ℚ) (33999620710035,34063388168628), powerIntervalFromScaled (2354334968115178729/1000000000000000000:ℚ) (35327193028958,35395526245232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9431793756931,9434409041644), powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397)⟩ ![
    ⟨⟨powerIntervalFromScaled (99352056733/51394944000:ℚ) (39915224498591,40179186636457), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40091243499777,40357215258638)⟩,⟨powerIntervalFromScaled (1790931029281281707/1000000000000000000:ℚ) (23605948166443,23637013560580), powerIntervalFromScaled (1844417575688448061/1000000000000000000:ℚ) (24652382500371,24686464467125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (35238540076712,35450531807077), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074)⟩,⟨powerIntervalFromScaled (1323262587093381707/1000000000000000000:ℚ) (15111173168716,15120728535209), powerIntervalFromScaled (1368577514632048061/1000000000000000000:ℚ) (15880056913240,15891306021997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (45042491915738,45366460508893), powerIntervalFromScaled (131307/64000:ℚ) (45230001337117,45556219796197)⟩,⟨powerIntervalFromScaled (2303657770995981707/1000000000000000000:ℚ) (34212123266731,34276616284827), powerIntervalFromScaled (2364318029444348061/1000000000000000000:ℚ) (35548206319662,35617307161979)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397), powerIntervalFromScaled (251/256:ℚ) (9592354613058,9594246844170)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40091243499777,40357215258638), powerIntervalFromScaled (99768837607/51394944000:ℚ) (40267668236817,40535657983941)⟩,⟨powerIntervalFromScaled (179950072760749327/100000000000000000:ℚ) (23772625986133,23804167175608), powerIntervalFromScaled (926614401298002753/500000000000000000:ℚ) (24826164551130,24860754166142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074), powerIntervalFromScaled (50132622553/27410636800:ℚ) (35532251544336,35747423130704)⟩,⟨powerIntervalFromScaled (132889999610409327/100000000000000000:ℚ) (15206156525774,15215917937541), powerIntervalFromScaled (687202658636152753/500000000000000000:ℚ) (15979827634476,15991300771806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (45230001337117,45556219796197), powerIntervalFromScaled (263133/128000:ℚ) (45417918831189,45746395810909)⟩,⟨powerIntervalFromScaled (231337651134149327/100000000000000000:ℚ) (34425076195204,34490298344909), powerIntervalFromScaled (1187151292646402753/500000000000000000:ℚ) (35769695516887,35839567756287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9592354613058,9594246844170), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (99768837607/51394944000:ℚ) (40267668236817,40535657983941), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40444498794555,40714514907619)⟩,⟨powerIntervalFromScaled (28251114519594547/15625000000000000:ℚ) (23939698051963,23971717963042), powerIntervalFromScaled (931020626700981199/500000000000000000:ℚ) (25000362853268,25035463207261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (35532251544336,35747423130704), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696)⟩,⟨powerIntervalFromScaled (41704051875185969/31250000000000000:ℚ) (15301200150667,15311168649730), powerIntervalFromScaled (690112747604831199/500000000000000000:ℚ) (16079668129279,16091366408803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (45417918831189,45746395810909), powerIntervalFromScaled (65913/32000:ℚ) (45606244478530,45936988643544)⟩,⟨powerIntervalFromScaled (36298381073300797/15625000000000000:ℚ) (34638478534002,34704433384419), powerIntervalFromScaled (1192144313497231199/500000000000000000:ℚ) (35991659645778,36062307050409)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (253/256:ℚ) (9754341874612,9755491779893)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40444498794555,40714514907619), powerIntervalFromScaled (100185618481/51394944000:ℚ) (40621735257677,40893786124751)⟩,⟨powerIntervalFromScaled (1816642826928746283/1000000000000000000:ℚ) (24107163399847,24139664956174), powerIntervalFromScaled (374170983991865927/200000000000000000:ℚ) (25174976430964,25210590612131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696), powerIntervalFromScaled (150991153133/82231910400:ℚ) (35827240270249,36045617303656)⟩,⟨powerIntervalFromScaled (1340151569326246283/1000000000000000000:ℚ) (15396302673591,15406479295045), powerIntervalFromScaled (277207607569965927/200000000000000000:ℚ) (16179576985019,16191501513216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (45606244478530,45936988643544), powerIntervalFromScaled (264171/128000:ℚ) (45794978359571,46127998384457)⟩,⟨powerIntervalFromScaled (2332817395326246283/1000000000000000000:ℚ) (34852329326626,34919020443859), powerIntervalFromScaled (478855229185985927/200000000000000000:ℚ) (36214097736419,36285524071537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9754341874612,9755491779893), powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150)⟩ ![
    ⟨⟨powerIntervalFromScaled (100185618481/51394944000:ℚ) (40621735257677,40893786124751), powerIntervalFromScaled (50197004459/25697472000:ℚ) (40799377710709,41073471730240)⟩,⟨powerIntervalFromScaled (36504304267592333/20000000000000000:ℚ) (24275021071416,24308007194015), powerIntervalFromScaled (469917448541469843/250000000000000000:ℚ) (25350004314093,25386135408105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (35827240270249,36045617303656), powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066)⟩,⟨powerIntervalFromScaled (26915314292736333/20000000000000000:ℚ) (15491462731496,15501848503518), powerIntervalFromScaled (347960733662119843/250000000000000000:ℚ) (16279552795831,16291704672054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (45794978359571,46127998384457), powerIntervalFromScaled (26469/12800:ℚ) (45984120554602,46319425123844)⟩,⟨powerIntervalFromScaled (46850790471380333/20000000000000000:ℚ) (35066627621472,35134058568630), powerIntervalFromScaled (601066283381569843/250000000000000000:ℚ) (36437008823788,36509217851763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150), powerIntervalFromScaled (255/256:ℚ) (9917756787432,9918144966047)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (40799377710709,41073471730240), powerIntervalFromScaled (20120479871/10278988800:ℚ) (40977426238021,41253571818811)⟩,⟨powerIntervalFromScaled (1833788481394745857/1000000000000000000:ℚ) (24443270113951,24476743721230), powerIntervalFromScaled (472121466990958063/250000000000000000:ℚ) (25525445538163,25562096628166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066), powerIntervalFromScaled (151584438607/82231910400:ℚ) (36123506757410,36345114890285)⟩,⟨powerIntervalFromScaled (1351372086554645857/1000000000000000000:ℚ) (15586678968035,15597274911899), powerIntervalFromScaled (349410043777808063/250000000000000000:ℚ) (16379594162558,16391974479043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (45984120554602,46319425123844), powerIntervalFromScaled (265209/128000:ℚ) (46173671143772,46511268951743)⟩,⟨powerIntervalFromScaled (2352262765784045857/1000000000000000000:ℚ) (35281372471797,35349546808998), powerIntervalFromScaled (603563895314258063/250000000000000000:ℚ) (36660391947717,36733387428036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9917756787432,9918144966047), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (20120479871/10278988800:ℚ) (40977426238021,41253571818811), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41155880923823,41434086485016)⟩,⟨powerIntervalFromScaled (921181311900937231/500000000000000000:ℚ) (24611909580323,24645873588079), powerIntervalFromScaled (237162891667460099/125000000000000000:ℚ) (25701299144255,25738473310878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (36123506757410,36345114890285), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (678485337870387231/500000000000000000:ℚ) (15681950033491,15692757163580), powerIntervalFromScaled (175428718599110099/125000000000000000:ℚ) (16479699692684,16492309534563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (46173671143772,46511268951743), powerIntervalFromScaled (519/250:ℚ) (46363630207087,46703529958037)⟩,⟨powerIntervalFromScaled (1180993557188487231/500000000000000000:ℚ) (35496562935663,35565484220038), powerIntervalFromScaled (303030935080222599/125000000000000000:ℚ) (36884246152850,36958031842120)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (739617643/2141456000:ℚ) (1061228746314,1072570935951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50279238005497577/100000000000000000:ℚ) (3624038677188,3629666624465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (580536906276,588421402181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1061228746314,1072570935951), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1950049656775,1965216414815)⟩,⟨powerIntervalFromScaled (314831156618333111/1000000000000000000:ℚ) (1815796138341,1820538383625), powerIntervalFromScaled (301629372231015257/500000000000000000:ℚ) (4742218309424,4747630468320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956), powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092)⟩,⟨powerIntervalFromScaled (403489026290633111/1000000000000000000:ℚ) (2618982222095,2624352206368), powerIntervalFromScaled (332008477896565257/500000000000000000:ℚ) (5463897998810,5468949260027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (580536906276,588421402181), powerIntervalFromScaled (1557/4000:ℚ) (1365785163945,1378732790614)⟩,⟨powerIntervalFromScaled (373479519038433111/1000000000000000000:ℚ) (2336599666184,2341799075029), powerIntervalFromScaled (325663964232915257/500000000000000000:ℚ) (5310469167335,5315610045753)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1950049656775,1965216414815), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2501397498439,2517879406694)⟩,⟨powerIntervalFromScaled (227811493158810337/500000000000000000:ℚ) (3133551789377,3139115857855), powerIntervalFromScaled (298879749274275019/500000000000000000:ℚ) (4678541937861,4683978229147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349)⟩,⟨powerIntervalFromScaled (279157829326060337/500000000000000000:ℚ) (4230058599498,4235626260299), powerIntervalFromScaled (343019230180625019/500000000000000000:ℚ) (5733491335719,5738369291578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1365785163945,1378732790614), powerIntervalFromScaled (3633/8000:ℚ) (1890776156115,1905760682489)⟩,⟨powerIntervalFromScaled (258417429369060337/500000000000000000:ℚ) (3774441109192,3780067622015), powerIntervalFromScaled (328092973915775019/500000000000000000:ℚ) (5369043101777,5374150556201)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2501397498439,2517879406694), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2804233785402,2821182697430)⟩,⟨powerIntervalFromScaled (63589199829670631/125000000000000000:ℚ) (3687217450212,3692845934955), powerIntervalFromScaled (580677388285488703/1000000000000000000:ℚ) (4482527571278,4488029754812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349), powerIntervalFromScaled (296642737/685265920:ℚ) (1709032713718,1723402148625)⟩,⟨powerIntervalFromScaled (77311456689733131/125000000000000000:ℚ) (4920044226690,4925382126842), powerIntervalFromScaled (683066973116488703/1000000000000000000:ℚ) (5696869634340,5701772289577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1890776156115,1905760682489), powerIntervalFromScaled (1557/3200:ℚ) (2187069168307,2202881480844)⟩,⟨powerIntervalFromScaled (71317965036995631/125000000000000000:ℚ) (4367531430465,4373066209291), powerIntervalFromScaled (641739522517888703/1000000000000000000:ℚ) (5195470410707,5200674028816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2804233785402,2821182697430), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779)⟩,⟨powerIntervalFromScaled (128668365418032519/250000000000000000:ℚ) (3751163152881,3756790496394), powerIntervalFromScaled (146510149645432311/250000000000000000:ℚ) (4543777804625,4549260779109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/685265920:ℚ) (1709032713718,1723402148625), powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024)⟩,⟨powerIntervalFromScaled (157894734286907519/250000000000000000:ℚ) (5074499102158,5079764518727), powerIntervalFromScaled (173890176437532311/250000000000000000:ℚ) (5851355530814,5856151578976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2187069168307,2202881480844), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (144167905398032519/250000000000000000:ℚ) (4436955230796,4442470877571), powerIntervalFromScaled (161939265072807311/250000000000000000:ℚ) (5267547005342,5272711750274)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3464774035784,3482222775526)⟩,⟨powerIntervalFromScaled (129106182222660241/250000000000000000:ℚ) (3770020495571,3775647183069), powerIntervalFromScaled (587188500597669039/1000000000000000000:ℚ) (4556922151892,4562400839058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024), powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848)⟩,⟨powerIntervalFromScaled (160124383514610241/250000000000000000:ℚ) (5180634103648,5185845534518), powerIntervalFromScaled (703885678053269039/1000000000000000000:ℚ) (5955031934366,5959752933352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (8823/16000:ℚ) (2848112800988,2865116084784)⟩,⟨powerIntervalFromScaled (144533849491210241/250000000000000000:ℚ) (4453590731385,4459101546130), powerIntervalFromScaled (649108251711469039/1000000000000000000:ℚ) (5283775233511,5288931017466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3464774035784,3482222775526), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3822680483292,3840142123145)⟩,⟨powerIntervalFromScaled (256986459548718441/500000000000000000:ℚ) (3743628377518,3749255942671), powerIntervalFromScaled (584127660590469547/1000000000000000000:ℚ) (4521900449162,4527390430489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848), powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133)⟩,⟨powerIntervalFromScaled (322625525249318441/500000000000000000:ℚ) (5237491714842,5242672853910), powerIntervalFromScaled (708046124571269547/1000000000000000000:ℚ) (6007064403567,6011746695066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2848112800988,2865116084784), powerIntervalFromScaled (4671/8000:ℚ) (3213179203397,3230514901177)⟩,⟨powerIntervalFromScaled (287467820647118441/500000000000000000:ℚ) (4417252242372,4422773488834), powerIntervalFromScaled (645793784070069547/1000000000000000000:ℚ) (5243996166155,5249173779560)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (27/64:ℚ) (1618593519614,1632623183923)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3822680483292,3840142123145), powerIntervalFromScaled (22216378083/34263296000:ℚ) (4008584956677,4025989622777)⟩,⟨powerIntervalFromScaled (10527401799848403/20000000000000000:ℚ) (3877686803923,3883307005346), powerIntervalFromScaled (281447389528724417/500000000000000000:ℚ) (4281372742869,4286928916975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2660297254458,2677044655630)⟩,⟨powerIntervalFromScaled (13225291734142403/20000000000000000:ℚ) (5430498238397,5435569575299), powerIntervalFromScaled (347038324950974417/500000000000000000:ℚ) (5832935373705,5837744463646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3213179203397,3230514901177), powerIntervalFromScaled (19203/32000:ℚ) (3404413535828,3421843299886)⟩,⟨powerIntervalFromScaled (11735694445630403/20000000000000000:ℚ) (4552297188071,4557777390387), powerIntervalFromScaled (311922453523474417/500000000000000000:ℚ) (4983036618669,4988345839105)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1618593519614,1632623183923), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (4008584956677,4025989622777), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4199139004386,4216442883861)⟩,⟨powerIntervalFromScaled (521936427786087213/1000000000000000000:ℚ) (3829568159103,3835191831807), powerIntervalFromScaled (69784460751583201/125000000000000000:ℚ) (4229611540956,4235179297667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2660297254458,2677044655630), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582)⟩,⟨powerIntervalFromScaled (660456153813987213/1000000000000000000:ℚ) (5420700534172,5425777700753), powerIntervalFromScaled (86638057029320701/125000000000000000:ℚ) (5820878630234,5825696208448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19203/32000:ℚ) (3404413535828,3421843299886), powerIntervalFromScaled (9861/16000:ℚ) (3601472141026,3618945558869)⟩,⟨powerIntervalFromScaled (581686160285287213/1000000000000000000:ℚ) (4494027708362,4499526382281), powerIntervalFromScaled (77336603512195701/125000000000000000:ℚ) (4922406794572,4927743641221)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4199139004386,4216442883861), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4594240692676,4611207090246)⟩,⟨powerIntervalFromScaled (248244142747648771/500000000000000000:ℚ) (3557163034989,3562788578050), powerIntervalFromScaled (282706783684049861/500000000000000000:ℚ) (4309683532371,4315232965979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582), powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326)⟩,⟨powerIntervalFromScaled (321142152443648771/500000000000000000:ℚ) (5201982484169,5207182652582), powerIntervalFromScaled (351949535290999861/500000000000000000:ℚ) (5955199193144,5959920068814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3601472141026,3618945558869), powerIntervalFromScaled (519/800:ℚ) (4013130223199,4030532976874)⟩,⟨powerIntervalFromScaled (277277848416248771/500000000000000000:ℚ) (4188073550870,4193649902834), powerIntervalFromScaled (312590126852049861/500000000000000000:ℚ) (4998790046386,5004091903650)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4594240692676,4611207090246), powerIntervalFromScaled (37032601337/51394944000:ℚ) (5008073175834,5024513619289)⟩,⟨powerIntervalFromScaled (481472902249932831/1000000000000000000:ℚ) (3399504243052,3405116443891), powerIntervalFromScaled (549781348746281887/1000000000000000000:ℚ) (4134956602687,4140543027523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303)⟩,⟨powerIntervalFromScaled (634578481348532831/1000000000000000000:ℚ) (5110115797000,5115363471765), powerIntervalFromScaled (695608987903281887/1000000000000000000:ℚ) (5851955125332,5856750747481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (4013130223199,4030532976874), powerIntervalFromScaled (10899/16000:ℚ) (4448285706634,4465396286190)⟩,⟨powerIntervalFromScaled (537384635559832831/1000000000000000000:ℚ) (3998063133808,4003670677642), powerIntervalFromScaled (607892395693981887/1000000000000000000:ℚ) (4796086962680,4801477685162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (5008073175834,5024513619289), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5440720884273,5456438438262)⟩,⟨powerIntervalFromScaled (462289568269682227/1000000000000000000:ℚ) (3201469555019,3207049085409), powerIntervalFromScaled (264991397216280749/500000000000000000:ℚ) (3917038606754,3922655290319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756)⟩,⟨powerIntervalFromScaled (622736660720282227/1000000000000000000:ℚ) (4969974538211,4975289806177), powerIntervalFromScaled (341594750494780749/500000000000000000:ℚ) (5698378216041,5703279860907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10899/16000:ℚ) (4448285706634,4465396286190), powerIntervalFromScaled (5709/8000:ℚ) (4907065083807,4923649368570)⟩,⟨powerIntervalFromScaled (515568475238882227/1000000000000000000:ℚ) (3760796693266,3766423719705), powerIntervalFromScaled (292980770676280749/500000000000000000:ℚ) (4542872990398,4548356257871)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5440720884273,5456438438262), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147)⟩,⟨powerIntervalFromScaled (392013084891767579/1000000000000000000:ℚ) (2509771394739,2515081225519), powerIntervalFromScaled (130776420752337333/250000000000000000:ℚ) (3842239290872,3847862138658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756), powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760)⟩,⟨powerIntervalFromScaled (567234327030467579/1000000000000000000:ℚ) (4330186033545,4335730408150), powerIntervalFromScaled (170931736753412333/250000000000000000:ℚ) (5704996854625,5709894059459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4907065083807,4923649368570), powerIntervalFromScaled (1557/2000:ℚ) (5895975655718,5910756867631)⟩,⟨powerIntervalFromScaled (438580753043367579/1000000000000000000:ℚ) (2962081356438,2967596258320), powerIntervalFromScaled (144117815763987333/250000000000000000:ℚ) (4434679762516,4440196062833)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (245705744264512769/500000000000000000:ℚ) (3503599845805,3509222078543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (110127976142335161/500000000000000000:ℚ) (1071608279363,1075273539886), powerIntervalFromScaled (333481566119512769/500000000000000000:ℚ) (5499722715141,5504752096407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5895975655718,5910756867631), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (269046217214212769/500000000000000000:ℚ) (4005839072138,4011445606010)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16488387753338,16527698201325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210031928053/400000000000:ℚ) (3863663484529,3869284792348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (519/400:ℚ) (17279273137957,17324333814590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (604743381459/1000000000000:ℚ) (4759456627513,4764862027855)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16488387753338,16527698201325), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19796563463017,19861046989282)⟩,⟨powerIntervalFromScaled (377383039512632831/1000000000000000000:ℚ) (2372740138723,2377964166899), powerIntervalFromScaled (199475617591212333/250000000000000000:ℚ) (7165710244233,7169362256845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16513746239175,16553238281135)⟩,⟨powerIntervalFromScaled (80370801901032831/1000000000000000000:ℚ) (241944938095,243325454898), powerIntervalFromScaled (116780399887537333/250000000000000000:ℚ) (3250990044590,3256579457013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17279273137957,17324333814590), powerIntervalFromScaled (5709/4000:ℚ) (21108146928260,21183372787245)⟩,⟨powerIntervalFromScaled (456471577974532831/1000000000000000000:ℚ) (3142170948322,3147737102712), powerIntervalFromScaled (232533762540287333/250000000000000000:ℚ) (8986031150065,8987500052989)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19796563463017,19861046989282), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21569729368090,21648830132740)⟩,⟨powerIntervalFromScaled (13064907971436403/20000000000000000:ℚ) (5333563655550,5338691472857), powerIntervalFromScaled (447415240540349861/500000000000000000:ℚ) (8487116882577,8489245555690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16513746239175,16553238281135), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18129525292170,18180961374580)⟩,⟨powerIntervalFromScaled (6499273523752403/20000000000000000:ℚ) (1902721428036,1907554318101), powerIntervalFromScaled (274021802632349861/500000000000000000:ℚ) (4115677719125,4121267542654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21108146928260,21183372787245), powerIntervalFromScaled (11937/8000:ℚ) (23173462766364,23266389082742)⟩,⟨powerIntervalFromScaled (15688074901922403/20000000000000000:ℚ) (6987477915740,6991308301983), powerIntervalFromScaled (528293188040449861/500000000000000000:ℚ) (10845120789905,10846468089483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21569729368090,21648830132740), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23422718774081,23517842724565)⟩,⟨powerIntervalFromScaled (191559985813060241/250000000000000000:ℚ) (6749947588193,6754004867755), powerIntervalFromScaled (1027009336625369547/1000000000000000000:ℚ) (10400635720075,10401261303260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18129525292170,18180961374580), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (105554883915060241/250000000000000000:ℚ) (2800420446564,2805875100116), powerIntervalFromScaled (664142844186369547/1000000000000000000:ℚ) (5465427222814,5470477557372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23173462766364,23266389082742), powerIntervalFromScaled (1557/1000:ℚ) (25339969416917,25452413637582)⟩,⟨powerIntervalFromScaled (231653320769910241/250000000000000000:ℚ) (8935850880928,8937388095867), powerIntervalFromScaled (1220466427927069547/1000000000000000000:ℚ) (13413229130882,13419261539264)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23422718774081,23517842724565), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25355845640476,25468436271133)⟩,⟨powerIntervalFromScaled (109715468223558131/125000000000000000:ℚ) (8248697826427,8251126130103), powerIntervalFromScaled (289481901058807311/250000000000000000:ℚ) (12412583102599,12416691388146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392)⟩,⟨powerIntervalFromScaled (64737358029108131/125000000000000000:ℚ) (3785917355839,3791543378267), powerIntervalFromScaled (194727628715282311/250000000000000000:ℚ) (6915362957576,6919263552700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25339969416917,25452413637582), powerIntervalFromScaled (519/320:ℚ) (27608098579502,27741929951765)⟩,⟨powerIntervalFromScaled (133681101259008131/125000000000000000:ℚ) (11040275413747,11041948484453), powerIntervalFromScaled (346319243074607311/250000000000000000:ℚ) (16166484095782,16178378920435)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25355845640476,25468436271133), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26352555787858,26474432486239)⟩,⟨powerIntervalFromScaled (51526664183394309/50000000000000000:ℚ) (10453279318661,10453988882833), powerIntervalFromScaled (592413856424975019/500000000000000000:ℚ) (12839936713423,12844852164444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392), powerIntervalFromScaled (296642737/201548800:ℚ) (22516057851838,22603250123154)⟩,⟨powerIntervalFromScaled (32742025851349309/50000000000000000:ℚ) (5352800275982,5357917097329), powerIntervalFromScaled (398854738270725019/500000000000000000:ℚ) (7163151833728,7166806455084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (27608098579502,27741929951765), powerIntervalFromScaled (26469/16000:ℚ) (28780402126703,28925643758043)⟩,⟨powerIntervalFromScaled (62787928878524309/50000000000000000:ℚ) (13988820823030,13996012496653), powerIntervalFromScaled (714974420015175019/500000000000000000:ℚ) (16940729621190,16954408487552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26352555787858,26474432486239), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27369413229675,27500950433297)⟩,⟨powerIntervalFromScaled (543643252886410337/500000000000000000:ℚ) (11312761772154,11314898534852), powerIntervalFromScaled (623502908594243767/500000000000000000:ℚ) (13845344863715,13852244111447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22516057851838,22603250123154), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440)⟩,⟨powerIntervalFromScaled (351818356085410337/500000000000000000:ℚ) (5951922884956,5956646174866), powerIntervalFromScaled (425884794851393767/500000000000000000:ℚ) (7891184414361,7894042199820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (28780402126703,28925643758043), powerIntervalFromScaled (6747/4000:ℚ) (29978266049603,30135403907165)⟩,⟨powerIntervalFromScaled (665035569828660337/500000000000000000:ℚ) (15225912838640,15235717221899), powerIntervalFromScaled (755225582287643767/500000000000000000:ℚ) (18365018695661,18382119606379)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27369413229675,27500950433297), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28406454323947,28548030853066)⟩,⟨powerIntervalFromScaled (571813695601928021/500000000000000000:ℚ) (12187301564486,12190993386074), powerIntervalFromScaled (654402352200015257/500000000000000000:ℚ) (14868452518446,14877485531870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563)⟩,⟨powerIntervalFromScaled (376002765728378021/500000000000000000:ℚ) (6565664258000,6569888795191), powerIntervalFromScaled (452716959874865257/500000000000000000:ℚ) (8635994563717,8637930931012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (29978266049603,30135403907165), powerIntervalFromScaled (27507/16000:ℚ) (31201740032594,31371266096422)⟩,⟨powerIntervalFromScaled (702256336598328021/500000000000000000:ℚ) (16498445928781,16511098856587), powerIntervalFromScaled (795564114367815257/500000000000000000:ℚ) (19828965318343,19849760306232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28406454323947,28548030853066), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29463714848604,29615713843453)⟩,⟨powerIntervalFromScaled (599773850438588767/500000000000000000:ℚ) (13075749307721,13081119540383), powerIntervalFromScaled (274042919700887513/200000000000000000:ℚ) (15908063138599,15919375036634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105)⟩,⟨powerIntervalFromScaled (399969493503638767/500000000000000000:ℚ) (7192725153840,7196349535022), powerIntervalFromScaled (191738591873927513/200000000000000000:ℚ) (9396270448267,9397165043428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31201740032594,31371266096422), powerIntervalFromScaled (14013/8000:ℚ) (32450872907369,32633285077745)⟩,⟨powerIntervalFromScaled (739538135870938767/500000000000000000:ℚ) (17805526540220,17821262216895), powerIntervalFromScaled (334394344386727513/200000000000000000:ℚ) (21331658793229,21356418241313)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29463714848604,29615713843453), powerIntervalFromScaled (57813506523/34263296000:ℚ) (29999938424058,30157293662677)⟩,⟨powerIntervalFromScaled (1280463677270367093/1000000000000000000:ℚ) (14396344226062,14404378732543), powerIntervalFromScaled (1376551740387916347/1000000000000000000:ℚ) (16016624530153,16028180534101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105), powerIntervalFromScaled (32334058333/20557977600:ℚ) (25883776481065,26001262698552)⟩,⟨powerIntervalFromScaled (872853563805267093/1000000000000000000:ℚ) (8181223206215,8183734410538), powerIntervalFromScaled (960948643975416347/1000000000000000000:ℚ) (9428924710242,9429772400628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (32450872907369,32633285077745), powerIntervalFromScaled (56571/32000:ℚ) (33085076463415,33274120225179)⟩,⟨powerIntervalFromScaled (1579179483146867093/1000000000000000000:ℚ) (19609876319622,19630107597968), powerIntervalFromScaled (1688234396638116347/1000000000000000000:ℚ) (21638182283606,21663770756566)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (29999938424058,30157293662677), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30541230020689,30704038880685)⟩,⟨powerIntervalFromScaled (1308661994036979063/1000000000000000000:ℚ) (14866062984823,14875090885853), powerIntervalFromScaled (703194229902128977/500000000000000000:ℚ) (16530933416727,16543661090436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (25883776481065,26001262698552), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048)⟩,⟨powerIntervalFromScaled (897045799737679063/1000000000000000000:ℚ) (8518152030992,8520240942566), powerIntervalFromScaled (493349964220278977/500000000000000000:ℚ) (9804288790389,9804585054535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (33085076463415,33274120225179), powerIntervalFromScaled (5709/3200:ℚ) (33725712683242,33921514691144)⟩,⟨powerIntervalFromScaled (1617175797972679063/1000000000000000000:ℚ) (20309269871789,20331313616223), powerIntervalFromScaled (864068020425078977/500000000000000000:ℚ) (22396187868944,22423854880027)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30541230020689,30704038880685), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31087593955983,31255954338170)⟩,⟨powerIntervalFromScaled (1336751797205517981/1000000000000000000:ℚ) (15338768087696,15348818692374), powerIntervalFromScaled (179515236956260229/125000000000000000:ℚ) (17048632603236,17062564472656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048), powerIntervalFromScaled (10975781269/6852659200:ℚ) (26891204202636,27018175209305)⟩,⟨powerIntervalFromScaled (921125972929017981/1000000000000000000:ℚ) (8857845262226,8859487813616), powerIntervalFromScaled (126542997845447729/125000000000000000:ℚ) (10182473170512,10182755103615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (33725712683242,33921514691144), powerIntervalFromScaled (57609/32000:ℚ) (34372787444227,34575475068348)⟩,⟨powerIntervalFromScaled (1655200063460817981/1000000000000000000:ℚ) (21017018558587,21040934063570), powerIntervalFromScaled (221009246083485229/125000000000000000:ℚ) (23163234937738,23193045380160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31087593955983,31255954338170), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31639034514601,31813044839429)⟩,⟨powerIntervalFromScaled (1364732193698133111/1000000000000000000:ℚ) (15814335970698,15825438032562), powerIntervalFromScaled (1465751026728045817/1000000000000000000:ℚ) (17569594045341,17584762056480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (26891204202636,27018175209305), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520)⟩,⟨powerIntervalFromScaled (945093218363433111/1000000000000000000:ℚ) (9200171164376,9201343772211), powerIntervalFromScaled (1037879816337145817/1000000000000000000:ℚ) (10563302197308,10564188588626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (34372787444227,34575475068348), powerIntervalFromScaled (3633/2000:ℚ) (35026306575853,35236007896370)⟩,⟨powerIntervalFromScaled (1693251542522533111/1000000000000000000:ℚ) (21733030303327,21758876657706), powerIntervalFromScaled (1808047332422145817/1000000000000000000:ℚ) (23939229741796,23971248308490)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31639034514601,31813044839429), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32195555948903,32375315152940)⟩,⟨powerIntervalFromScaled (1392602312287977361/1000000000000000000:ℚ) (16292645945113,16304827665458), powerIntervalFromScaled (149527485704037577/100000000000000000:ℚ) (18093692549059,18110128071010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520), powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081)⟩,⟨powerIntervalFromScaled (968946692411877361/1000000000000000000:ℚ) (9545001919309,9545681482187), powerIntervalFromScaled (106330646325447577/100000000000000000:ℚ) (10946941367416,10948457969921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35026306575853,35236007896370), powerIntervalFromScaled (58647/32000:ℚ) (35686275860524,35903119662564)⟩,⟨powerIntervalFromScaled (1731329518413177361/1000000000000000000:ℚ) (22457215716246,22485051804081), powerIntervalFromScaled (184805530800277577/100000000000000000:ℚ) (24724081182819,24758372366959)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32195555948903,32375315152940), powerIntervalFromScaled (120076654101/68526592000:ℚ) (32475723314591,32658394219785)⟩,⟨powerIntervalFromScaled (1434385359968892759/1000000000000000000:ℚ) (17018256265852,17032116804760), powerIntervalFromScaled (1496254835484304847/1000000000000000000:ℚ) (18111173621279,18127651825848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28178852537475,28318209885558)⟩,⟨powerIntervalFromScaled (1006709629212592759/1000000000000000000:ℚ) (10099052537989,10099204953009), powerIntervalFromScaled (1062236402061604847/1000000000000000000:ℚ) (10930707675924,10932197188056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (35686275860524,35903119662564), powerIntervalFromScaled (117813/64000:ℚ) (36018681104578,36239144660708)⟩,⟨powerIntervalFromScaled (1783457351130992759/1000000000000000000:ℚ) (23460895765759,23491548566276), powerIntervalFromScaled (1854329879576604847/1000000000000000000:ℚ) (24847908445997,24882561710550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (32475723314591,32658394219785), powerIntervalFromScaled (90428293997/51394944000:ℚ) (32757162479457,32942770011927)⟩,⟨powerIntervalFromScaled (1448378039235482837/1000000000000000000:ℚ) (17263517608147,17277956439901), powerIntervalFromScaled (302158746707717931/200000000000000000:ℚ) (18371158209359,18388274247894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28178852537475,28318209885558), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246)⟩,⟨powerIntervalFromScaled (1018690961523882837/1000000000000000000:ℚ) (10276708593942,10277138096329), powerIntervalFromScaled (214944860014097931/200000000000000000:ℚ) (11120640528920,11122449296313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117813/64000:ℚ) (36018681104578,36239144660708), powerIntervalFromScaled (29583/16000:ℚ) (36352701034367,36576816802932)⟩,⟨powerIntervalFromScaled (1802673818234182837/1000000000000000000:ℚ) (23834437149260,23866155240506), powerIntervalFromScaled (374839682527817931/200000000000000000:ℚ) (25241318818595,25277128710652)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (32757162479457,32942770011927), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33039873966185,33228443115602)⟩,⟨powerIntervalFromScaled (365585695261165117/250000000000000000:ℚ) (17509411454031,17524435438628), powerIntervalFromScaled (381326412742103119/250000000000000000:ℚ) (18631845494958,18649606761849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246), powerIntervalFromScaled (67931186773/41115955200:ℚ) (28702750584522,28847229212643)⟩,⟨powerIntervalFromScaled (257660874943190117/250000000000000000:ℚ) (10454927194669,10455639394229), powerIntervalFromScaled (271796065168128119/250000000000000000:ℚ) (11311193810618,11313327876073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (36352701034367,36576816802932), powerIntervalFromScaled (118851/64000:ℚ) (36688336359801,36916136885853)⟩,⟨powerIntervalFromScaled (455474159133915117/250000000000000000:ℚ) (24209994907828,24242793102761), powerIntervalFromScaled (473518756998378119/250000000000000000:ℚ) (25636872012236,25673854325181)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33039873966185,33228443115602), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33323858295536,33515414114907)⟩,⟨powerIntervalFromScaled (1476279483238844283/1000000000000000000:ℚ) (17755923636197,17771539565274), powerIntervalFromScaled (769895236417257717/500000000000000000:ℚ) (18893220871756,18911634691040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (28702750584522,28847229212643), powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820)⟩,⟨powerIntervalFromScaled (1042567145072544283/1000000000000000000:ℚ) (10633693686316,10634694132859), powerIntervalFromScaled (549808086262907717/500000000000000000:ℚ) (11502352489046,11504817833379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118851/64000:ℚ) (36688336359801,36916136885853), powerIntervalFromScaled (11937/6400:ℚ) (37025587787997,37257105702984)⟩,⟨powerIntervalFromScaled (1841125722600444283/1000000000000000000:ℚ) (24587558735382,24621451821428), powerIntervalFromScaled (956979815821107717/500000000000000000:ℚ) (26034557578854,26072728081589)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33323858295536,33515414114907), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33609115986359,33803683591824)⟩,⟨powerIntervalFromScaled (745094022419091747/500000000000000000:ℚ) (18003040137921,18019254734971), powerIntervalFromScaled (48570252672560677/31250000000000000:ℚ) (19155269883772,19174343509330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29231705996296,29381401992445)⟩,⟨powerIntervalFromScaled (527230899843791747/500000000000000000:ℚ) (10812993609469,10814287792976), powerIntervalFromScaled (17375311337250651/15625000000000000:ℚ) (11694101724345,11696904266547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37025587787997,37257105702984), powerIntervalFromScaled (119889/64000:ℚ) (37364456023294,37599724044763)⟩,⟨powerIntervalFromScaled (930180497042141747/500000000000000000:ℚ) (24967118463264,25002121202381), powerIntervalFromScaled (15108219771998763/7812500000000000:ℚ) (26434365207031,26473739644020)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33609115986359,33803683591824), powerIntervalFromScaled (45955753841/25697472000:ℚ) (33895647555607,34093252126227)⟩,⟨powerIntervalFromScaled (15040683660161721/10000000000000000:ℚ) (18250747089788,18267567010376), powerIntervalFromScaled (1568678376712655831/1000000000000000000:ℚ) (19417978222138,19437718837892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29231705996296,29381401992445), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800)⟩,⟨powerIntervalFromScaled (10663273670098721/10000000000000000:ℚ) (10992812693903,10994406044703), powerIntervalFromScaled (1124395411069955831/1000000000000000000:ℚ) (11886426863686,11889572461081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (37364456023294,37599724044763), powerIntervalFromScaled (15051/8000:ℚ) (37704941767282,37943992698571)⟩,⟨powerIntervalFromScaled (18796023697096721/10000000000000000:ℚ) (25348664056829,25384791185569), powerIntervalFromScaled (1953752433947055831/1000000000000000000:ℚ) (26836284718661,26876878809969)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (33895647555607,34093252126227), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34183453518353,34384120295908)⟩,⟨powerIntervalFromScaled (379480087019138119/250000000000000000:ℚ) (18499030766537,18516462598518), powerIntervalFromScaled (791540617679863171/500000000000000000:ℚ) (19681331722000,19701746442114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800), powerIntervalFromScaled (69117757721/41115955200:ℚ) (29765723172497,29920733156800)⟩,⟨powerIntervalFromScaled (269540937884013119/250000000000000000:ℚ) (11173136853544,11175034742486), powerIntervalFromScaled (568371260724463171/500000000000000000:ℚ) (12079313436379,12082807884784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (37704941767282,37943992698571), powerIntervalFromScaled (120927/64000:ℚ) (38047045718824,38289912448764)⟩,⟨powerIntervalFromScaled (474712442311013119/250000000000000000:ℚ) (25732185612178,25769451841746), powerIntervalFromScaled (986830225322663171/500000000000000000:ℚ) (27240306065722,27282135507065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34183453518353,34384120295908), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34472534387802,34676288676586)⟩,⟨powerIntervalFromScaled (1531743893431233883/1000000000000000000:ℚ) (18747877584020,18765927847756), powerIntervalFromScaled (1597456551661724631/1000000000000000000:ℚ) (19945316359511,19966412228590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (29765723172497,29920733156800), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014)⟩,⟨powerIntervalFromScaled (1089970858845633883/1000000000000000000:ℚ) (11353952181645,11356159920277), powerIntervalFromScaled (1149061150404524631/1000000000000000000:ℚ) (12272747149199,12276596183091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (38047045718824,38289912448764), powerIntervalFromScaled (60723/32000:ℚ) (38390768574075,38637484076694)⟩,⟨powerIntervalFromScaled (1918103113478333883/1000000000000000000:ℚ) (26117673352997,26156093369320), powerIntervalFromScaled (1993576091672524631/1000000000000000000:ℚ) (27646419327173,27689499789958)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34472534387802,34676288676586), powerIntervalFromScaled (372095671783/205579776000:ℚ) (34762890675307,34969757841924)⟩,⟨powerIntervalFromScaled (772769452788905489/500000000000000000:ℚ) (18997274096243,19015949244822), powerIntervalFromScaled (64472168681512467/40000000000000000:ℚ) (20209918248920,20231702242211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30304806478671,30465227599683)⟩,⟨powerIntervalFromScaled (550874297789255489/500000000000000000:ℚ) (11535244946139,11537767786889), powerIntervalFromScaled (46454047712548467/40000000000000000:ℚ) (12466713881881,12470923174564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (38390768574075,38637484076694), powerIntervalFromScaled (24393/12800:ℚ) (38736111026507,38986708360734)⟩,⟨powerIntervalFromScaled (968681162102555489/500000000000000000:ℚ) (26505117627490,26544706091276), powerIntervalFromScaled (80539970756752467/40000000000000000:ℚ) (28054614705939,28098961837313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (34762890675307,34969757841924), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35054522890382,35264528363547)⟩,⟨powerIntervalFromScaled (389826322269596119/250000000000000000:ℚ) (19247206992516,19266513411968), powerIntervalFromScaled (1626124124104164969/1000000000000000000:ℚ) (20475123639769,20497602663362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30304806478671,30465227599683), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739)⟩,⟨powerIntervalFromScaled (278374217353696119/250000000000000000:ℚ) (11717001585198,11719844721555), powerIntervalFromScaled (1173612544723364969/1000000000000000000:ℚ) (12661199682805,12665774846575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (38736111026507,38986708360734), powerIntervalFromScaled (30621/16000:ℚ) (39083073766930,39337586076303)⟩,⟨powerIntervalFromScaled (489156831049596119/250000000000000000:ℚ) (26894508905430,26935280452238), powerIntervalFromScaled (2033429895379764969/1000000000000000000:ℚ) (28464882526014,28510511948908)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35054522890382,35264528363547), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35347431540717,35560600811054)⟩,⟨powerIntervalFromScaled (314608589907774239/200000000000000000:ℚ) (19497663094692,19517607104210), powerIntervalFromScaled (25631502603908497/15625000000000000:ℚ) (20740918914165,20764099805192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739), powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823)⟩,⟨powerIntervalFromScaled (225043117810734239/200000000000000000:ℚ) (11899208702953,11902377269651), powerIntervalFromScaled (37057659478970119/31250000000000000:ℚ) (12856190764833,12861137351157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (39083073766930,39337586076303), powerIntervalFromScaled (123003/64000:ℚ) (39431657483514,39690117995888)⟩,⟨powerIntervalFromScaled (395179607438734239/200000000000000000:ℚ) (27285837775309,27327807015610), powerIntervalFromScaled (16041936602605811/7812500000000000:ℚ) (28877213229644,28924140542823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35347431540717,35560600811054), powerIntervalFromScaled (188272656419/102789888000:ℚ) (35641617132192,35857975752037)⟩,⟨powerIntervalFromScaled (396687948397325871/250000000000000000:ℚ) (19748629354505,19769217206661), powerIntervalFromScaled (1654680239616056721/1000000000000000000:ℚ) (21007290584148,21031180110990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305)⟩,⟨powerIntervalFromScaled (284226166048625871/250000000000000000:ℚ) (12081853065393,12085352138603), powerIntervalFromScaled (1198048766942856721/1000000000000000000:ℚ) (13051673501326,13056997001009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (39431657483514,39690117995888), powerIntervalFromScaled (61761/32000:ℚ) (39781862861809,40044304889068)⟩,⟨powerIntervalFromScaled (498793596967250871/250000000000000000:ℚ) (27679094941585,27722276460827), powerIntervalFromScaled (2073313153319156721/1000000000000000000:ℚ) (29291597374611,29339838152719)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (221/256:ℚ) (7332994692617,7343783204327)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (35641617132192,35857975752037), powerIntervalFromScaled (44386696433/24185856000:ℚ) (35789188938452,36007151834408)⟩,⟨powerIntervalFromScaled (1608320625050448537/1000000000000000000:ℚ) (20145570268991,20167186426714), powerIntervalFromScaled (6615864189209171/4000000000000000:ℚ) (20993927563393,21017781416132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305), powerIntervalFromScaled (47166195183/27410636800:ℚ) (31260405650761,31430531601132)⟩,⟨powerIntervalFromScaled (1156452901703248537/1000000000000000000:ℚ) (12389289749780,12393354681667), powerIntervalFromScaled (4785216095898771/4000000000000000:ℚ) (13023667496723,13028936720344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (39781862861809,40044304889068), powerIntervalFromScaled (247563/128000:ℚ) (39957573887621,40222019190460)⟩,⟨powerIntervalFromScaled (2022345198012148537/1000000000000000000:ℚ) (28236469924383,28281384314862), powerIntervalFromScaled (8301811131629971/4000000000000000:ℚ) (29336163087159,29384545662843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7332994692617,7343783204327), powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (35789188938452,36007151834408), powerIntervalFromScaled (126009508841/68526592000:ℚ) (35937080168887,36156653752092)⟩,⟨powerIntervalFromScaled (807594454744957941/500000000000000000:ℚ) (20272502548254,20294450078719), powerIntervalFromScaled (1661040896717473527/1000000000000000000:ℚ) (21126423298460,21150631439438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (31260405650761,31430531601132), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31398188775685,31569725711301)⟩,⟨powerIntervalFromScaled (581155290360407941/500000000000000000:ℚ) (12481896462343,12486134150282), powerIntervalFromScaled (1202348092638373527/1000000000000000000:ℚ) (13120767274736,13126225073086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247563/128000:ℚ) (39957573887621,40222019190460), powerIntervalFromScaled (124041/64000:ℚ) (40133690584765,40400147522537)⟩,⟨powerIntervalFromScaled (1016013702203407941/500000000000000000:ℚ) (28435949943229,28481488638165), powerIntervalFromScaled (2085390273761973527/1000000000000000000:ℚ) (29543433445386,29592476870445)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822), powerIntervalFromScaled (223/256:ℚ) (7473721911532,7484043192097)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (35937080168887,36156653752092), powerIntervalFromScaled (757540266731/411159552000:ℚ) (36085290886230,36306481575478)⟩,⟨powerIntervalFromScaled (1622049950159113407/1000000000000000000:ℚ) (20399556617950,20421837060956), powerIntervalFromScaled (13032099080112829/7812500000000000:ℚ) (21259054071814,21283618139808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31398188775685,31569725711301), powerIntervalFromScaled (142091871023/82231910400:ℚ) (31536289339965,31709243430352)⟩,⟨powerIntervalFromScaled (1168160810838913407/1000000000000000000:ℚ) (12574606443886,12579018136283), powerIntervalFromScaled (18881013558466283/15625000000000000:ℚ) (13217981068818,13223628767683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (40133690584765,40400147522537), powerIntervalFromScaled (248601/128000:ℚ) (40310213038209,40578689980689)⟩,⟨powerIntervalFromScaled (2041710991746913407/1000000000000000000:ℚ) (28635909485773,28682076143041), powerIntervalFromScaled (65479047586735691/31250000000000000:ℚ) (29751209234845,29800917362618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7473721911532,7484043192097), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (36085290886230,36306481575478), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36233821153101,36456635374836)⟩,⟨powerIntervalFromScaled (1628903735715808391/1000000000000000000:ℚ) (20526730889796,20549345776862), powerIntervalFromScaled (418792347810511973/250000000000000000:ℚ) (21391818248543,21416739873849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (31536289339965,31709243430352), powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688)⟩,⟨powerIntervalFromScaled (1174003581089308391/1000000000000000000:ℚ) (12667418094672,12672005032645), powerIntervalFromScaled (303603584256811973/250000000000000000:ℚ) (13315307236573,13321146154262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248601/128000:ℚ) (40310213038209,40578689980689), powerIntervalFromScaled (1557/800:ℚ) (40487141332758,40757646660129)⟩,⟨powerIntervalFromScaled (2051395950913708391/1000000000000000000:ℚ) (28836347429024,28883145703381), powerIntervalFromScaled (526317629942836973/250000000000000000:ℚ) (29959489319367,30009866000210)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (225/256:ℚ) (7615857097034,7625693767197)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36233821153101,36456635374836), powerIntervalFromScaled (253502231367/137053184000:ℚ) (36382671032011,36607115220309)⟩,⟨powerIntervalFromScaled (1635750254877061507/1000000000000000000:ℚ) (20654023783033,20676974637410), powerIntervalFromScaled (1682223011075716861/1000000000000000000:ℚ) (21524714201283,21549995005727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688), powerIntervalFromScaled (142685156497/82231910400:ℚ) (31813443051855,31989249992571)⟩,⟨powerIntervalFromScaled (1179838880561661507/1000000000000000000:ℚ) (12760329824171,12765093241561), powerIntervalFromScaled (1220436488301916861/1000000000000000000:ℚ) (13412744144802,13418775592157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (40487141332758,40757646660129), powerIntervalFromScaled (249639/128000:ℚ) (40664475553060,40937017655892)⟩,⟨powerIntervalFromScaled (2061082272842761507/1000000000000000000:ℚ) (29037262656625,29084696199711), powerIntervalFromScaled (2115213254634016861/1000000000000000000:ℚ) (30168272569422,30219321650716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7615857097034,7625693767197), powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (36382671032011,36607115220309), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36531840585360,36757921181921)⟩,⟨powerIntervalFromScaled (410647374104850321/250000000000000000:ℚ) (20781433724370,20804722061051), powerIntervalFromScaled (844634764608336427/500000000000000000:ℚ) (21657740310142,21683381907093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (31813443051855,31989249992571), powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127)⟩,⟨powerIntervalFromScaled (296416674600950321/250000000000000000:ℚ) (12853340050965,12858281174348), powerIntervalFromScaled (613225654718636427/500000000000000000:ℚ) (13510290169389,13516515449797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (249639/128000:ℚ) (40664475553060,40937017655892), powerIntervalFromScaled (125079/64000:ℚ) (40842215783603,41116803062838)⟩,⟨powerIntervalFromScaled (517692487131075321/250000000000000000:ℚ) (29238654058796,29286726519142), powerIntervalFromScaled (1062578858654186427/500000000000000000:ℚ) (30377557862032,30429283188180)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564), powerIntervalFromScaled (227/256:ℚ) (7759401632652,7768736171802)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36531840585360,36757921181921), powerIntervalFromScaled (763473121471/411159552000:ℚ) (36681329875441,36909053329575)⟩,⟨powerIntervalFromScaled (824710724589030131/500000000000000000:ℚ) (20908959147902,20932586473643), powerIntervalFromScaled (424077233297962579/250000000000000000:ℚ) (21790894962640,21816898957026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127), powerIntervalFromScaled (47759480657/27410636800:ℚ) (32091867315722,32270551881346)⟩,⟨powerIntervalFromScaled (595743511910480131/500000000000000000:ℚ) (12946447202639,12951567251339), powerIntervalFromScaled (308114697092237579/250000000000000000:ℚ) (13607943695207,13614364104614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (40842215783603,41116803062838), powerIntervalFromScaled (250677/128000:ℚ) (41020362108719,41297002975651)⟩,⟨powerIntervalFromScaled (1040229484501180131/500000000000000000:ℚ) (29440520532256,29489235555287), powerIntervalFromScaled (533775974449862579/250000000000000000:ℚ) (30587344080713,30639749493146)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7759401632652,7768736171802), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (36681329875441,36909053329575), powerIntervalFromScaled (63746361263/34263296000:ℚ) (36831138964435,37060511733050)⟩,⟨powerIntervalFromScaled (1656246102046811147/1000000000000000000:ℚ) (21036598495056,21060566308383), powerIntervalFromScaled (425835302648116653/250000000000000000:ℚ) (21924176553626,21950544541942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (32091867315722,32270551881346), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079)⟩,⟨powerIntervalFromScaled (1197299846074911147/1000000000000000000:ℚ) (13039649715676,13044949901774), powerIntervalFromScaled (309614728273841653/250000000000000000:ℚ) (13705703116006,13712319942924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250677/128000:ℚ) (41020362108719,41297002975651), powerIntervalFromScaled (62799/32000:ℚ) (41198914612580,41477617488840)⟩,⟨powerIntervalFromScaled (2090149325374611147/1000000000000000000:ℚ) (29642860980161,29692222208196), powerIntervalFromScaled (536262946542866653/250000000000000000:ℚ) (30797630115388,30850719452568)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (229/256:ℚ) (7904356891013,7913171638187)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (36831138964435,37060511733050), powerIntervalFromScaled (766439548841/411159552000:ℚ) (36981267914416,37212296462009)⟩,⟨powerIntervalFromScaled (1663063443976790197/1000000000000000000:ℚ) (21164350214503,21188660005728), powerIntervalFromScaled (855183174537129091/500000000000000000:ℚ) (22057583485221,22084317055546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079), powerIntervalFromScaled (28774345489/16446382080:ℚ) (32371562658876,32553149688042)⟩,⟨powerIntervalFromScaled (1203105154484090197/1000000000000000000:ℚ) (13132946035357,13138427563708), powerIntervalFromScaled (622225835838779091/500000000000000000:ℚ) (13803566834318,13810381359839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (41198914612580,41477617488840), powerIntervalFromScaled (50343/25600:ℚ) (41377873379204,41658646696742)⟩,⟨powerIntervalFromScaled (2099841008791290197/1000000000000000000:ℚ) (29845674312016,29895685384278), powerIntervalFromScaled (1077500686273779091/500000000000000000:ℚ) (31008414862332,31062191959754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7904356891013,7913171638187), powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (36981267914416,37212296462009), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37131716787349,37364407585990)⟩,⟨powerIntervalFromScaled (834936731988273073/500000000000000000:ℚ) (21292212762104,21316866013341), powerIntervalFromScaled (1717384336356355003/1000000000000000000:ℚ) (22191114166747,22218214898752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (32371562658876,32553149688042), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817)⟩,⟨powerIntervalFromScaled (604451469211273073/500000000000000000:ℚ) (13226334615665,13231998683906), powerIntervalFromScaled (1250437052239055003/1000000000000000000:ℚ) (13901533261366,13908546759172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50343/25600:ℚ) (41377873379204,41658646696742), powerIntervalFromScaled (126117/64000:ℚ) (41557238492452,41840090693519)⟩,⟨powerIntervalFromScaled (1054767005227673073/500000000000000000:ℚ) (30048959443624,30099623996240), powerIntervalFromScaled (2164952647109255003/1000000000000000000:ℚ) (31219697224096,31274165914293)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966), powerIntervalFromScaled (231/256:ℚ) (8050724234022,8059001388893)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37131716787349,37364407585990), powerIntervalFromScaled (256468658737/137053184000:ℚ) (37282485645093,37516845174414)⟩,⟨powerIntervalFromScaled (1676676151110825283/1000000000000000000:ℚ) (21420184600831,21445182786006), powerIntervalFromScaled (26943674378447103/15625000000000000:ℚ) (22324767014651,22352236479616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817), powerIntervalFromScaled (144465012919/82231910400:ℚ) (32652529606667,32837044001850)⟩,⟨powerIntervalFromScaled (1214693187319325283/1000000000000000000:ℚ) (13319813919176,13325661717741), powerIntervalFromScaled (19631485046315853/15625000000000000:ℚ) (13999600816947,14006814553323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (41557238492452,41840090693519), powerIntervalFromScaled (252753/128000:ℚ) (41737010036027,42021949573160)⟩,⟨powerIntervalFromScaled (2119228321621125283/1000000000000000000:ℚ) (30252715296998,30304036963006), powerIntervalFromScaled (2123931250092983/976562500000000:ℚ) (31431476109430,31486640221975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8050724234022,8059001388893), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (37282485645093,37516845174414), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37433574549398,37669609296584)⟩,⟨powerIntervalFromScaled (1683471494501209759/1000000000000000000:ℚ) (21548264200720,21573608785587), powerIntervalFromScaled (865699404255986541/500000000000000000:ℚ) (22458540452464,22486380213288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (32652529606667,32837044001850), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452)⟩,⟨powerIntervalFromScaled (1220475890658609759/1000000000000000000:ℚ) (13413382416976,13419415129108), powerIntervalFromScaled (631192816049386541/500000000000000000:ℚ) (14097767929362,14105183163207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (41737010036027,42021949573160), powerIntervalFromScaled (31659/16000:ℚ) (41917188093482,42204223429483)⟩,⟨powerIntervalFromScaled (2128923933594609759/1000000000000000000:ℚ) (30456940800310,30508923209662), powerIntervalFromScaled (1092430110900936541/500000000000000000:ℚ) (31643750433239,31699613794747)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (233/256:ℚ) (8198505013039,8206226636890)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37433574549398,37669609296584), powerIntervalFromScaled (772372403581/411159552000:ℚ) (37584983561906,37822700021681)⟩,⟨powerIntervalFromScaled (169025948332435159/100000000000000000:ℚ) (21676450038785,21702142480939), powerIntervalFromScaled (1738395269136353687/1000000000000000000:ℚ) (22592432910705,22620644521919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452), powerIntervalFromScaled (48352766131/27410636800:ℚ) (32934768682499,33122235409800)⟩,⟨powerIntervalFromScaled (122625103797865159/100000000000000000:ℚ) (13507038588560,13513257390322), powerIntervalFromScaled (1268348807948253687/1000000000000000000:ℚ) (14196033035299,14203651018136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (41917188093482,42204223429483), powerIntervalFromScaled (253791/128000:ℚ) (42097772748212,42386912356135)⟩,⟨powerIntervalFromScaled (213862083773275159/100000000000000000:ℚ) (30661634887821,30714281667386), powerIntervalFromScaled (2194816502581753687/1000000000000000000:ℚ) (31856519116492,31913085550626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8198505013039,8206226636890), powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (37584983561906,37822700021681), powerIntervalFromScaled (128975936211/68526592000:ℚ) (37736712744154,37976117418770)⟩,⟨powerIntervalFromScaled (1697040106812072657/1000000000000000000:ℚ) (21804740598964,21830782347855), powerIntervalFromScaled (1745384530061605009/1000000000000000000:ℚ) (22726442826843,22755027834626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (32934768682499,33122235409800), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940)⟩,⟨powerIntervalFromScaled (1232018618871372657/1000000000000000000:ℚ) (13600780921739,13607186982027), powerIntervalFromScaled (1274304558878605009/1000000000000000000:ℚ) (14294394579765,14302216555753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (42097772748212,42386912356135), powerIntervalFromScaled (25431/12800:ℚ) (42278764083459,42570016446591)⟩,⟨powerIntervalFromScaled (2148319025442672657/1000000000000000000:ℚ) (30866796499809,30920111273379), powerIntervalFromScaled (2204774432843705009/1000000000000000000:ℚ) (32069781086177,32127054413648)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847), powerIntervalFromScaled (235/256:ℚ) (8347700569048,8354848585733)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (37736712744154,37976117418770), powerIntervalFromScaled (775338830951/411159552000:ℚ) (37888762157573,38129861556797)⟩,⟨powerIntervalFromScaled (1703813354250875323/1000000000000000000:ℚ) (21933134372057,21959526869003), powerIntervalFromScaled (438091644829018337/250000000000000000:ℚ) (22860568645224,22889528587411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940), powerIntervalFromScaled (145651583867/82231910400:ℚ) (33218280407846,33408724496782)⟩,⟨powerIntervalFromScaled (1237778622982075323/1000000000000000000:ℚ) (13694607912552,13701202393106), powerIntervalFromScaled (320063218328643337/250000000000000000:ℚ) (14392851015976,14400878221924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (42278764083459,42570016446591), powerIntervalFromScaled (254829/128000:ℚ) (42460162182312,42753535794157)⟩,⟨powerIntervalFromScaled (2158018488181375323/1000000000000000000:ℚ) (31072424582507,31126410970802), powerIntervalFromScaled (553683500763018337/250000000000000000:ℚ) (32283535275225,32341519313797)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8347700569048,8354848585733), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (37888762157573,38129861556797), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38041131863487,38283932504590)⟩,⟨powerIntervalFromScaled (855289607490752063/500000000000000000:ℚ) (22061629855666,22088374533867), powerIntervalFromScaled (219917675623503261/125000000000000000:ℚ) (22994808817004,23024145223102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (33218280407846,33408724496782), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107)⟩,⟨powerIntervalFromScaled (621765520004402063/500000000000000000:ℚ) (13788518065172,13795302120593), powerIntervalFromScaled (160774217467465761/125000000000000000:ℚ) (14491400805280,14499634470655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (42460162182312,42753535794157), powerIntervalFromScaled (63837/32000:ℚ) (42641967127710,42937470491969)⟩,⟨powerIntervalFromScaled (1083859608727702063/500000000000000000:ℚ) (31278518088047,31333179708714), powerIntervalFromScaled (278086900465740761/125000000000000000:ℚ) (32497780622448,32556479186942)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (237/256:ℚ) (8498312232832,8504868429715)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38041131863487,38283932504590), powerIntervalFromScaled (259435086107/137053184000:ℚ) (38193821923115,38438330330862)⟩,⟨powerIntervalFromScaled (343467535679633833/200000000000000000:ℚ) (22190225554125,22217323838677), powerIntervalFromScaled (1766308995225726159/1000000000000000000:ℚ) (23129161800101,23158876191300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107), powerIntervalFromScaled (8602639373/4837171200:ℚ) (33503065302263,33696511845561)⟩,⟨powerIntervalFromScaled (249855171940353833/200000000000000000:ℚ) (13882509891822,13889484669579), powerIntervalFromScaled (1292127146695626159/1000000000000000000:ℚ) (14590042417062,14598483764004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (42641967127710,42937470491969), powerIntervalFromScaled (255867/128000:ℚ) (42824179002436,43121820632996)⟩,⟨powerIntervalFromScaled (435484240964093833/200000000000000000:ℚ) (31485075974392,31540416442017), powerIntervalFromScaled (2234658025439126159/1000000000000000000:ℚ) (32712516072486,32771932974781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8498312232832,8504868429715), powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (38193821923115,38438330330862), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38346832397570,38593055104208)⟩,⟨powerIntervalFromScaled (862044366974260281/500000000000000000:ℚ) (22318919978451,22346373286359), powerIntervalFromScaled (13853666704973189/7812500000000000:ℚ) (23263626059130,23293719948316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (33503065302263,33696511845561), powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662)⟩,⟨powerIntervalFromScaled (627506535931660281/500000000000000000:ℚ) (13976581912690,13983748553135), powerIntervalFromScaled (20282079418468253/15625000000000000:ℚ) (14688774328673,14697424572004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (42824179002436,43121820632996), powerIntervalFromScaled (128193/64000:ℚ) (43006797889124,43306586310037)⟩,⟨powerIntervalFromScaled (1093562220940310281/500000000000000000:ℚ) (31692097205275,31748120131380), powerIntervalFromScaled (70144451838108381/31250000000000000:ℚ) (32927740575741,32987879624777)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102), powerIntervalFromScaled (239/256:ℚ) (8650341325127,8656287354013)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38346832397570,38593055104208), powerIntervalFromScaled (781271685691/411159552000:ℚ) (38500163347862,38748106893106)⟩,⟨powerIntervalFromScaled (1730832371132308003/1000000000000000000:ℚ) (22447711646268,22475521386459), powerIntervalFromScaled (1780222422286276367/1000000000000000000:ℚ) (23398200065338,23428674957107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662), powerIntervalFromScaled (9789210321/5482127360:ℚ) (33789123883407,33985598036793)⟩,⟨powerIntervalFromScaled (1260742666346808003/1000000000000000000:ℚ) (14070732655838,14078092292218), powerIntervalFromScaled (1303971536654976367/1000000000000000000:ℚ) (14787595025326,14796455372564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (43006797889124,43306586310037), powerIntervalFromScaled (51381/25600:ℚ) (43189823870258,43491767615725)⟩,⟨powerIntervalFromScaled (2196828920287708003/1000000000000000000:ℚ) (31899580750130,31956289743181), powerIntervalFromScaled (2254588494548176367/1000000000000000000:ℚ) (33143453088313,33204318090097)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8650341325127,8656287354013), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (38500163347862,38748106893106), powerIntervalFromScaled (16307393737/8565824000:ℚ) (38653814834896,38903485765920)⟩,⟨powerIntervalFromScaled (1737568579502244583/1000000000000000000:ℚ) (22576599081771,22604766655111), powerIntervalFromScaled (1787168235698753337/1000000000000000000:ℚ) (23532882296551,23563739687221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (33789123883407,33985598036793), powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210)⟩,⟨powerIntervalFromScaled (1266464633056744583/1000000000000000000:ℚ) (14164960657123,14172514415592), powerIntervalFromScaled (1309882497027753337/1000000000000000000:ℚ) (14886503000030,14895574651398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (43189823870258,43491767615725), powerIntervalFromScaled (16089/8000:ℚ) (43373257028170,43677364642525)⟩,⟨powerIntervalFromScaled (2206534631741844583/1000000000000000000:ℚ) (32107525584056,32164924249467), powerIntervalFromScaled (2264556123359253337/1000000000000000000:ℚ) (33359652571940,33421247329547)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (241/256:ℚ) (8803789156788,8809106534839)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (38653814834896,38903485765920), powerIntervalFromScaled (784238113061/411159552000:ℚ) (38807786919472,39059191790896)⟩,⟨powerIntervalFromScaled (1744297348662340809/1000000000000000000:ℚ) (22705580815650,22734107614953), powerIntervalFromScaled (179410676685545469/100000000000000000:ℚ) (23667671237118,23698912614741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210), powerIntervalFromScaled (147431440289/82231910400:ℚ) (34076456667046,34275983649039)⟩,⟨powerIntervalFromScaled (1272178961947940809/1000000000000000000:ℚ) (14259264460113,14267013459748), powerIntervalFromScaled (131578595266975469/100000000000000000:ℚ) (14985496753505,14994780901944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (43373257028170,43677364642525), powerIntervalFromScaled (257943/128000:ℚ) (43557097445043,43863377482737)⟩,⟨powerIntervalFromScaled (2216241567989740809/1000000000000000000:ℚ) (32315930687731,32374022627866), powerIntervalFromScaled (227452533603955469/100000000000000000:ℚ) (33576337993954,33638666307531)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8803789156788,8809106534839), powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (38807786919472,39059191790896), powerIntervalFromScaled (392860663373/205579776000:ℚ) (38962079662287,39215225036168)⟩,⟨powerIntervalFromScaled (1751018668268017369/1000000000000000000:ℚ) (22834655385041,22863542795085), powerIntervalFromScaled (450259501048743507/250000000000000000:ℚ) (23802565377854,23834192222229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (34076456667046,34275983649039), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276)⟩,⟨powerIntervalFromScaled (1277885643025417369/1000000000000000000:ℚ) (14353642616012,14361587968819), powerIntervalFromScaled (330420473101443507/250000000000000000:ℚ) (15084574794096,15094072625277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (43557097445043,43863377482737), powerIntervalFromScaled (129231/64000:ℚ) (43741345202913,44049806228495)⟩,⟨powerIntervalFromScaled (2225949720825117369/1000000000000000000:ℚ) (32524795047370,32583583861549), powerIntervalFromScaled (571124030856918507/250000000000000000:ℚ) (33793508327204,33856573993972)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599), powerIntervalFromScaled (243/256:ℚ) (8958657028945,8963327139579)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (38962079662287,39215225036168), powerIntervalFromScaled (262401513477/137053184000:ℚ) (39116693123936,39371585569754)⟩,⟨powerIntervalFromScaled (1757732528025515749/1000000000000000000:ℚ) (22963821333466,22993070731007), powerIntervalFromScaled (90398096810615233/50000000000000000:ℚ) (23937563215980,23969576998666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276), powerIntervalFromScaled (148024725763/82231910400:ℚ) (34365064167078,34567669258787)⟩,⟨powerIntervalFromScaled (1283584666343515749/1000000000000000000:ℚ) (14448093683570,14456236494502), powerIntervalFromScaled (66378515255780233/50000000000000000:ℚ) (15183735637696,15193448330032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (43741345202913,44049806228495), powerIntervalFromScaled (258981/128000:ℚ) (43926000383664,44236650971768)⟩,⟨powerIntervalFromScaled (2235659082088115749/1000000000000000000:ℚ) (32734117654668,32793606939171), powerIntervalFromScaled (114723423820685233/50000000000000000:ℚ) (34011162550011,34074969364270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8958657028945,8963327139579), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (39116693123936,39371585569754), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39271627364909,39528273459556)⟩,⟨powerIntervalFromScaled (882219458845829963/500000000000000000:ℚ) (23093077210786,23122689964570), powerIntervalFromScaled (362975710291700259/200000000000000000:ℚ) (24072663255070,24105065439400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (34365064167078,34567669258787), powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312)⟩,⟨powerIntervalFromScaled (644638011002929963/500000000000000000:ℚ) (14542616229016,14550957595982), powerIntervalFromScaled (266690235946820259/200000000000000000:ℚ) (15282977807680,15292906532337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (43926000383664,44236650971768), powerIntervalFromScaled (519/256:ℚ) (44111063069035,44423911804362)⟩,⟨powerIntervalFromScaled (1122684821832229963/500000000000000000:ℚ) (32943897506732,33004090854804), powerIntervalFromScaled (460888477187820259/200000000000000000:ℚ) (34229299646115,34293851399246)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (245/256:ℚ) (9114946233150,9118950326932)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39271627364909,39528273459556), powerIntervalFromScaled (790170967801/411159552000:ℚ) (39426882445595,39685288773366)⟩,⟨powerIntervalFromScaled (442784456768276323/250000000000000000:ℚ) (23222421573135,23252399043913), powerIntervalFromScaled (182178783854037789/100000000000000000:ℚ) (24207864005004,24240656046095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312), powerIntervalFromScaled (49539337079/27410636800:ℚ) (34654946895541,34860655440461)⟩,⟨powerIntervalFromScaled (323739925041176323/250000000000000000:ℚ) (14637208825972,14645749839853), powerIntervalFromScaled (133932450524987789/100000000000000000:ℚ) (15382299834813,15392445755723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (44111063069035,44423911804362), powerIntervalFromScaled (260019/128000:ℚ) (44296533340616,44611588817917)⟩,⟨powerIntervalFromScaled (563770349371426323/250000000000000000:ℚ) (33154133606044,33215034607895), powerIntervalFromScaled (231441784299547789/100000000000000000:ℚ) (34447918604607,34513219085075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9114946233150,9118950326932), powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (39426882445595,39685288773366), powerIntervalFromScaled (131942363581/68526592000:ℚ) (39582458426280,39842631578860)⟩,⟨powerIntervalFromScaled (1777829246026174809/1000000000000000000:ℚ) (23351852982876,23382196523418), powerIntervalFromScaled (36573795722398153/20000000000000000:ℚ) (24343163981906,24376347326675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (34654946895541,34860655440461), powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719)⟩,⟨powerIntervalFromScaled (1300635691020774809/1000000000000000000:ℚ) (14731870055388,14740611800047), powerIntervalFromScaled (26903805414116153/20000000000000000:ℚ) (15481700257194,15492064531065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (44296533340616,44611588817917), powerIntervalFromScaled (130269/64000:ℚ) (44482411279852,44799682103912)⟩,⟨powerIntervalFromScaled (2264794335528274809/1000000000000000000:ℚ) (33364824960389,33426437203204), powerIntervalFromScaled (46487896772502153/20000000000000000:ℚ) (34667018419893,34733071413252)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839), powerIntervalFromScaled (247/256:ℚ) (9272658051531,9275977247044)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (39582458426280,39842631578860), powerIntervalFromScaled (793137395171/411159552000:ℚ) (39738355367149,40000301943601)⟩,⟨powerIntervalFromScaled (446128291114023791/250000000000000000:ℚ) (23481370008539,23512080963646), powerIntervalFromScaled (9177921914565849/5000000000000000:ℚ) (24478561708089,24512137795261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719), powerIntervalFromScaled (149211296711/82231910400:ℚ) (34946105362630,35154942766442)⟩,⟨powerIntervalFromScaled (326575996205573791/250000000000000000:ℚ) (14826598505455,14835542057751), powerIntervalFromScaled (6755242325986349/5000000000000000:ℚ) (15581177620159,15591761396489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (44482411279852,44799682103912), powerIntervalFromScaled (261057/128000:ℚ) (44668696968041,44988191753664)⟩,⟨powerIntervalFromScaled (568627112453323791/250000000000000000:ℚ) (33575970582811,33638297650751), powerIntervalFromScaled (11671866819597349/5000000000000000:ℚ) (34886598091621,34953407380514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9272658051531,9275977247044), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (39738355367149,40000301943601), powerIntervalFromScaled (99327576107/51394944000:ℚ) (39894573328286,40158299935041)⟩,⟨powerIntervalFromScaled (1791189572316971231/1000000000000000000:ℚ) (23610971224778,23642050931296), powerIntervalFromScaled (1842471617691000661/1000000000000000000:ℚ) (24614055712015,24648025972142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (34946105362630,35154942766442), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860)⟩,⟨powerIntervalFromScaled (1311964571865071231/1000000000000000000:ℚ) (14921392771543,14930539201340), powerIntervalFromScaled (1356899077872900661/1000000000000000000:ℚ) (15680730476230,15691534897317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (44668696968041,44988191753664), powerIntervalFromScaled (32697/16000:ℚ) (44855390486334,45177117858327)⟩,⟨powerIntervalFromScaled (2284223732406171231/1000000000000000000:ℚ) (33787569491560,33850614965763), powerIntervalFromScaled (2344353410019600661/1000000000000000000:ℚ) (35106656624643,35174225988809)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (249/256:ℚ) (9431793756931,9434409041644)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (39894573328286,40158299935041), powerIntervalFromScaled (265367940847/137053184000:ℚ) (40051112369672,40316625620519)⟩,⟨powerIntervalFromScaled (449464614902861941/250000000000000000:ℚ) (23740655212321,23772104999153), powerIntervalFromScaled (1849351479277778729/1000000000000000000:ℚ) (24749644528237,24784010383705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860), powerIntervalFromScaled (29960916437/16446382080:ℚ) (35238540076712,35450531807077)⟩,⟨powerIntervalFromScaled (329404360623111941/250000000000000000:ℚ) (15016251456131,15025601826317), powerIntervalFromScaled (1362742097933578729/1000000000000000000:ℚ) (15780357385035,15791383585990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (44855390486334,45177117858327), powerIntervalFromScaled (52419/25600:ℚ) (45042491915738,45366460508893)⟩,⟨powerIntervalFromScaled (573485043854061941/250000000000000000:ℚ) (33999620710035,34063388168628), powerIntervalFromScaled (2354334968115178729/1000000000000000000:ℚ) (35327193028958,35395526245232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9431793756931,9434409041644), powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (40051112369672,40316625620519), powerIntervalFromScaled (398793518113/205579776000:ℚ) (40207972551190,40475279067262)⟩,⟨powerIntervalFromScaled (1804519816389381707/1000000000000000000:ℚ) (23870420557897,23902241746021), powerIntervalFromScaled (1856223956550848061/1000000000000000000:ℚ) (24885326697341,24920089562387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (35238540076712,35450531807077), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074)⟩,⟨powerIntervalFromScaled (1323262587093381707/1000000000000000000:ℚ) (15111173168716,15120728535209), powerIntervalFromScaled (1368577514632048061/1000000000000000000:ℚ) (15880056913240,15891306021997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (45042491915738,45366460508893), powerIntervalFromScaled (131307/64000:ℚ) (45230001337117,45556219796197)⟩,⟨powerIntervalFromScaled (2303657770995981707/1000000000000000000:ℚ) (34212123266731,34276616284827), powerIntervalFromScaled (2364318029444348061/1000000000000000000:ℚ) (35548206319662,35617307161979)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397), powerIntervalFromScaled (251/256:ℚ) (9592354613058,9594246844170)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (40207972551190,40475279067262), powerIntervalFromScaled (799070249911/411159552000:ℚ) (40365153932620,40634260342385)⟩,⟨powerIntervalFromScaled (181117363274879327/100000000000000000:ℚ) (24000265854220,24032459756698), powerIntervalFromScaled (931544519220202753/500000000000000000:ℚ) (25021100765905,25056262046628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074), powerIntervalFromScaled (50132622553/27410636800:ℚ) (35532251544336,35747423130704)⟩,⟨powerIntervalFromScaled (132889999610409327/100000000000000000:ℚ) (15206156525774,15215917937541), powerIntervalFromScaled (687202658636152753/500000000000000000:ℚ) (15979827634476,15991300771806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (45230001337117,45556219796197), powerIntervalFromScaled (263133/128000:ℚ) (45417918831189,45746395810909)⟩,⟨powerIntervalFromScaled (231337651134149327/100000000000000000:ℚ) (34425076195204,34490298344909), powerIntervalFromScaled (1187151292646402753/500000000000000000:ℚ) (35769695516887,35839567756287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9592354613058,9594246844170), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (40365153932620,40634260342385), powerIntervalFromScaled (66712788633/34263296000:ℚ) (40522656573644,40793569512894)⟩,⟨powerIntervalFromScaled (56806871838573469/31250000000000000:ℚ) (24130189699911,24162757621905), powerIntervalFromScaled (934973356964731199/500000000000000000:ℚ) (25156965286461,25192526380831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (35532251544336,35747423130704), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696)⟩,⟨powerIntervalFromScaled (41704051875185969/31250000000000000:ℚ) (15301200150667,15311168649730), powerIntervalFromScaled (690112747604831199/500000000000000000:ℚ) (16079668129279,16091366408803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (45417918831189,45746395810909), powerIntervalFromScaled (65913/32000:ℚ) (45606244478530,45936988643544)⟩,⟨powerIntervalFromScaled (36298381073300797/15625000000000000:ℚ) (34638478534002,34704433384419), powerIntervalFromScaled (1192144313497231199/500000000000000000:ℚ) (35991659645778,36062307050409)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (253/256:ℚ) (9754341874612,9755491779893)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (40522656573644,40793569512894), powerIntervalFromScaled (802036677281/411159552000:ℚ) (40680480533843,40953206645682)⟩,⟨powerIntervalFromScaled (1824458604837646283/1000000000000000000:ℚ) (24260190699467,24293133938251), powerIntervalFromScaled (375359394410485927/200000000000000000:ℚ) (25292918817419,25328881115297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696), powerIntervalFromScaled (150991153133/82231910400:ℚ) (35827240270249,36045617303656)⟩,⟨powerIntervalFromScaled (1340151569326246283/1000000000000000000:ℚ) (15396302673591,15406479295045), powerIntervalFromScaled (277207607569965927/200000000000000000:ℚ) (16179576985019,16191501513216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (45606244478530,45936988643544), powerIntervalFromScaled (264171/128000:ℚ) (45794978359571,46127998384457)⟩,⟨powerIntervalFromScaled (2332817395326246283/1000000000000000000:ℚ) (34852329326626,34919020443859), powerIntervalFromScaled (478855229185985927/200000000000000000:ℚ) (36214097736419,36285524071537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9754341874612,9755491779893), powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150)⟩ ![
    ⟨⟨powerIntervalFromScaled (802036677281/411159552000:ℚ) (40680480533843,40953206645682), powerIntervalFromScaled (401759945483/205579776000:ℚ) (40838625872700,41113171807534)⟩,⟨powerIntervalFromScaled (36621794819924333/20000000000000000:ℚ) (24390267463198,24423587308173), powerIntervalFromScaled (470909950473819843/250000000000000000:ℚ) (25428959923039,25465324806185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (35827240270249,36045617303656), powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066)⟩,⟨powerIntervalFromScaled (26915314292736333/20000000000000000:ℚ) (15491462731496,15501848503518), powerIntervalFromScaled (347960733662119843/250000000000000000:ℚ) (16279552795831,16291704672054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (45794978359571,46127998384457), powerIntervalFromScaled (26469/12800:ℚ) (45984120554602,46319425123844)⟩,⟨powerIntervalFromScaled (46850790471380333/20000000000000000:ℚ) (35066627621472,35134058568630), powerIntervalFromScaled (601066283381569843/250000000000000000:ℚ) (36437008823788,36509217851763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150), powerIntervalFromScaled (255/256:ℚ) (9917756787432,9918144966047)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (40838625872700,41113171807534), powerIntervalFromScaled (15784374601/8061952000:ℚ) (40997092649598,41273465065124)⟩,⟨powerIntervalFromScaled (1837713297593845857/1000000000000000000:ℚ) (24520418607195,24554116339902), powerIntervalFromScaled (472618798148783063/250000000000000000:ℚ) (25565087173381,25601856015467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066), powerIntervalFromScaled (151584438607/82231910400:ℚ) (36123506757410,36345114890285)⟩,⟨powerIntervalFromScaled (1351372086554645857/1000000000000000000:ℚ) (15586678968035,15597274911899), powerIntervalFromScaled (349410043777808063/250000000000000000:ℚ) (16379594162558,16391974479043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (45984120554602,46319425123844), powerIntervalFromScaled (265209/128000:ℚ) (46173671143772,46511268951743)⟩,⟨powerIntervalFromScaled (2352262765784045857/1000000000000000000:ℚ) (35281372471797,35349546808998), powerIntervalFromScaled (603563895314258063/250000000000000000:ℚ) (36660391947717,36733387428036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9917756787432,9918144966047), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (15784374601/8061952000:ℚ) (40997092649598,41273465065124), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41155880923823,41434086485016)⟩,⟨powerIntervalFromScaled (922164632479787231/500000000000000000:ℚ) (24650642753272,24684719647404), powerIntervalFromScaled (237162891667460099/125000000000000000:ℚ) (25701299144255,25738473310878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (36123506757410,36345114890285), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (678485337870387231/500000000000000000:ℚ) (15681950033491,15692757163580), powerIntervalFromScaled (175428718599110099/125000000000000000:ℚ) (16479699692684,16492309534563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (46173671143772,46511268951743), powerIntervalFromScaled (519/250:ℚ) (46363630207087,46703529958037)⟩,⟨powerIntervalFromScaled (1180993557188487231/500000000000000000:ℚ) (35496562935663,35565484220038), powerIntervalFromScaled (303030935080222599/125000000000000000:ℚ) (36884246152850,36958031842120)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T0Pack4Fast.wy smallRowParametersB0T0Pack4Fast.wz smallRowParametersB0T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(5325031273129/8000000000000:ℚ),(4367303273129/8000000000000:ℚ),(181033/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (559686231/4282912000:ℚ) (136519140468,139325782400)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52368063065047577/100000000000000000:ℚ) (3848474905694,3854097324061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (232871063/1606092000:ℚ) (169995793600,173310439744)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52368063065047577/100000000000000000:ℚ) (3848474905694,3854097324061)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (136519140468,139325782400), powerIntervalFromScaled (6508454567/25697472000:ℚ) (551530551066,559156914420)⟩,⟨powerIntervalFromScaled (455437106657833111/1000000000000000000:ℚ) (3131664826622,3137228433604), powerIntervalFromScaled (347864852523315257/500000000000000000:ℚ) (5853454344393,5858248900932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956), powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092)⟩,⟨powerIntervalFromScaled (403489026290633111/1000000000000000000:ℚ) (2618982222095,2624352206368), powerIntervalFromScaled (332008477896565257/500000000000000000:ℚ) (5463897998810,5468949260027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (169995793600,173310439744), powerIntervalFromScaled (882523/3212184:ℚ) (654836764769,663351626007)⟩,⟨powerIntervalFromScaled (445017635499133111/1000000000000000000:ℚ) (3026479968135,3032015069516), powerIntervalFromScaled (346191019866715257/500000000000000000:ℚ) (5811924733117,5816748590433)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (551530551066,559156914420), powerIntervalFromScaled (1077816421/3426329600:ℚ) (871324725309,881460552770)⟩,⟨powerIntervalFromScaled (309632435855010337/500000000000000000:ℚ) (4929126798709,4934460639340), powerIntervalFromScaled (368805704559725019/500000000000000000:ℚ) (6380994932384,6385379150822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349)⟩,⟨powerIntervalFromScaled (279157829326060337/500000000000000000:ℚ) (4230058599498,4235626260299), powerIntervalFromScaled (343019230180625019/500000000000000000:ℚ) (5733491335719,5738369291578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (654836764769,663351626007), powerIntervalFromScaled (1090913437/3212184000:ℚ) (1024209122011,1035329862501)⟩,⟨powerIntervalFromScaled (301938970368460337/500000000000000000:ℚ) (4749405427079,4754814779772), powerIntervalFromScaled (363640393874575019/500000000000000000:ℚ) (6249510175560,6254003124912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (871324725309,881460552770), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1268581477071,1281055784546)⟩,⟨powerIntervalFromScaled (82840786240720631/125000000000000000:ℚ) (5448227654627,5453288373822), powerIntervalFromScaled (194832876147757311/250000000000000000:ℚ) (6920881154468,6924776417679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349), powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024)⟩,⟨powerIntervalFromScaled (74184675809745631/125000000000000000:ℚ) (4629151811184,4634605909421), powerIntervalFromScaled (179678453027257311/250000000000000000:ℚ) (6141144554649,6145723943764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (1024209122011,1035329862501), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (80172056040895631/125000000000000000:ℚ) (5191131853241,5196337762729), powerIntervalFromScaled (191010766230207311/250000000000000000:ℚ) (6721398824840,6725482523981)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1268581477071,1281055784546), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1496748341011,1510281953189)⟩,⟨powerIntervalFromScaled (178404702781085241/250000000000000000:ℚ) (6076987349427,6081616541267), powerIntervalFromScaled (772862832639269039/1000000000000000000:ℚ) (6836248822532,6840225119010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024), powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848)⟩,⟨powerIntervalFromScaled (160124383514610241/250000000000000000:ℚ) (5180634103648,5185845534518), powerIntervalFromScaled (703885678053269039/1000000000000000000:ℚ) (5955031934366,5959752933352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (561399637/1284873600:ℚ) (1742885001727,1757375693867)⟩,⟨powerIntervalFromScaled (172227359264135241/250000000000000000:ℚ) (5768946129333,5773799832337), powerIntervalFromScaled (751612211224869039/1000000000000000000:ℚ) (6560595608855,6564824635771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1496748341011,1510281953189), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1744840136735,1759337735960)⟩,⟨powerIntervalFromScaled (361026678907968441/500000000000000000:ℚ) (6183314490070,6187860585964), powerIntervalFromScaled (780930230067769547/1000000000000000000:ℚ) (6941849658539,6945724599864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848), powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133)⟩,⟨powerIntervalFromScaled (322625525249318441/500000000000000000:ℚ) (5237491714842,5242672853910), powerIntervalFromScaled (708046124571269547/1000000000000000000:ℚ) (6007064403567,6011746695066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1742885001727,1757375693867), powerIntervalFromScaled (1507694311/3212184000:ℚ) (2027179380487,2042570481311)⟩,⟨powerIntervalFromScaled (346865041640418441/500000000000000000:ℚ) (5828636474893,5833448595747), powerIntervalFromScaled (756316563996169547/1000000000000000000:ℚ) (6621302464585,6625477326490)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1744840136735,1759337735960), powerIntervalFromScaled (9617235707/20557977600:ℚ) (2013016938601,2028367907400)⟩,⟨powerIntervalFromScaled (14522645230602403/20000000000000000:ℚ) (6234946741081,6239451475279), powerIntervalFromScaled (98081271000858201/125000000000000000:ℚ) (6990718600253,6994545804688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582)⟩,⟨powerIntervalFromScaled (12916889798238403/20000000000000000:ℚ) (5244603989002,5249781272314), powerIntervalFromScaled (88506000524458201/125000000000000000:ℚ) (6007087944002,6011770217833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (2027179380487,2042570481311), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2334148882910,2350299484495)⟩,⟨powerIntervalFromScaled (13878782076412403/20000000000000000:ℚ) (5831229095440,5836039388962), powerIntervalFromScaled (94552030453958201/125000000000000000:ℚ) (6622590720909,6626764424142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (2013016938601,2028367907400), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2301429112447,2317508365787)⟩,⟨powerIntervalFromScaled (362929078970598771/500000000000000000:ℚ) (6231472698806,6235980236554), powerIntervalFromScaled (392012886973299861/500000000000000000:ℚ) (6982508194748,6986343455960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582), powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326)⟩,⟨powerIntervalFromScaled (321142152443648771/500000000000000000:ℚ) (5201982484169,5207182652582), powerIntervalFromScaled (351949535290999861/500000000000000000:ℚ) (5955199193144,5959920068814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2334148882910,2350299484495), powerIntervalFromScaled (429021187/803046000:ℚ) (2663960915252,2680713895714)⟩,⟨powerIntervalFromScaled (344768802474248771/500000000000000000:ℚ) (5776713011991,5781561357535), powerIntervalFromScaled (375956289757849861/500000000000000000:ℚ) (6564466288624,6568691887495)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2301429112447,2317508365787), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2610218487476,2626887209891)⟩,⟨powerIntervalFromScaled (721235543189732831/1000000000000000000:ℚ) (6172978974153,6177533270709), powerIntervalFromScaled (779062506769181887/1000000000000000000:ℚ) (6917355054456,6921253725508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303)⟩,⟨powerIntervalFromScaled (634578481348532831/1000000000000000000:ℚ) (5110115797000,5115363471765), powerIntervalFromScaled (695608987903281887/1000000000000000000:ℚ) (5851955125332,5856750747481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2663960915252,2680713895714), powerIntervalFromScaled (3640559933/6424368000:ℚ) (3016773503279,3033956342780)⟩,⟨powerIntervalFromScaled (680528629900832831/1000000000000000000:ℚ) (5665646172024,5670569601849), powerIntervalFromScaled (742809326488681887/1000000000000000000:ℚ) (6447485451098,6451813104379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2610218487476,2626887209891), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2939519324638,2956625628146)⟩,⟨powerIntervalFromScaled (712270849281282227/1000000000000000000:ℚ) (6060049954570,6064692122050), powerIntervalFromScaled (384884131634180749/500000000000000000:ℚ) (6795880236080,6799894621935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756)⟩,⟨powerIntervalFromScaled (622736660720282227/1000000000000000000:ℚ) (4969974538211,4975289806177), powerIntervalFromScaled (341594750494780749/500000000000000000:ℚ) (5698378216041,5703279860907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (3016773503279,3033956342780), powerIntervalFromScaled (384895037/642436800:ℚ) (3392736343332,3410161853450)⟩,⟨powerIntervalFromScaled (666917226750882227/1000000000000000000:ℚ) (5499163937709,5504193662991), powerIntervalFromScaled (364556380844030749/500000000000000000:ℚ) (6272762470815,6277236496813)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2939519324638,2956625628146), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3660159321115,3677635732221)⟩,⟨powerIntervalFromScaled (661892866584367579/1000000000000000000:ℚ) (5438116540305,5443183325615), powerIntervalFromScaled (193306459743212333/250000000000000000:ℚ) (6840989283792,6844961083524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756), powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760)⟩,⟨powerIntervalFromScaled (567234327030467579/1000000000000000000:ℚ) (4330186033545,4335730408150), powerIntervalFromScaled (170931736753412333/250000000000000000:ℚ) (5704996854625,5709894059459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3392736343332,3410161853450), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (606459549903867579/1000000000000000000:ℚ) (4779408412676,4784805871504), powerIntervalFromScaled (181976034275862333/250000000000000000:ℚ) (6257418898869,6261905426692)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3660159321115,3677635732221), powerIntervalFromScaled (927505853/1070728000:ℚ) (7386098976669,7396712661445)⟩,⟨powerIntervalFromScaled (163330893030035161/500000000000000000:ℚ) (1917417053921,1922264660070), powerIntervalFromScaled (380837033944362769/500000000000000000:ℚ) (6690657127843,6694769068826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (110127976142335161/500000000000000000:ℚ) (1071608279363,1075273539886), powerIntervalFromScaled (333481566119512769/500000000000000000:ℚ) (5499722715141,5504752096407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (110127976142335161/500000000000000000:ℚ) (1071608279363,1075273539886), powerIntervalFromScaled (353111246585262769/500000000000000000:ℚ) (5984239251844,5988938608332)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7386098976669,7396712661445), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12483846022626,12497041306593)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225218525064264839/500000000000000000:ℚ) (3081044461304,3086595035709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12483846022626,12497041306593), powerIntervalFromScaled (8715372299/6424368000:ℚ) (18973900579606,19031857441452)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (178745878895462333/250000000000000000:ℚ) (6094150645201,6098766614775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (200178887863537333/250000000000000000:ℚ) (7203035110931,7206648905980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063)⟩,⟨powerIntervalFromScaled (8113585649510241/250000000000000000:ℚ) (63438821995,63931502245), powerIntervalFromScaled (244538070985737333/250000000000000000:ℚ) (9679170214722,9679652763457)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (18973900579606,19031857441452), powerIntervalFromScaled (24291105191/17131648000:ℚ) (20819058122539,20891881747534)⟩,⟨powerIntervalFromScaled (54105240792620631/125000000000000000:ℚ) (2905044620876,2910539845748), powerIntervalFromScaled (175068037968832311/250000000000000000:ℚ) (5909958159843,5914712128459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392)⟩,⟨powerIntervalFromScaled (64737358029108131/125000000000000000:ℚ) (3785917355839,3791543378267), powerIntervalFromScaled (194727628715282311/250000000000000000:ℚ) (6915362957576,6919263552700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23673371979559,23770718732857)⟩,⟨powerIntervalFromScaled (86735497130133131/125000000000000000:ℚ) (5830545285278,5835356060935), powerIntervalFromScaled (247038962601907311/250000000000000000:ℚ) (9825651877277,9825916090202)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (20819058122539,20891881747534), powerIntervalFromScaled (38011826377/25697472000:ℚ) (22754091717521,22843349668952)⟩,⟨powerIntervalFromScaled (266968369620460337/500000000000000000:ℚ) (3960254037052,3965866161325), powerIntervalFromScaled (410859715560625019/500000000000000000:ℚ) (7483688922796,7487005995377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440)⟩,⟨powerIntervalFromScaled (305961362196860337/500000000000000000:ℚ) (4843100988228,4848472246016), powerIntervalFromScaled (446121640035025019/500000000000000000:ℚ) (8450918200142,8453093031231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23673371979559,23770718732857), powerIntervalFromScaled (252516587/160609200:ℚ) (25863716610202,25981015856721)⟩,⟨powerIntervalFromScaled (409684062471460337/500000000000000000:ℚ) (7452099068581,7455450353852), powerIntervalFromScaled (567743024949075019/500000000000000000:ℚ) (12059639242426,12063097890800)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (22754091717521,22843349668952), powerIntervalFromScaled (15834797987/10278988800:ℚ) (24779382646605,24886688020183)⟩,⟨powerIntervalFromScaled (317155720117288767/500000000000000000:ℚ) (5106941683799,5112190955126), powerIntervalFromScaled (471335210555865257/500000000000000000:ℚ) (9165376275664,9166597549979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105)⟩,⟨powerIntervalFromScaled (352110865851438767/500000000000000000:ℚ) (5959229353540,5963947255697), powerIntervalFromScaled (502025682151965257/500000000000000000:ℚ) (10059771709234,10059863502624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (25863716610202,25981015856721), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28155782826932,28294915731084)⟩,⟨powerIntervalFromScaled (472636964751338767/500000000000000000:ℚ) (9202768142874,9203937110334), powerIntervalFromScaled (641746596100915257/500000000000000000:ℚ) (14446576091770,14454715722540)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (24779382646605,24886688020183), powerIntervalFromScaled (9499901003/6046464000:ℚ) (25825989912606,25942937724517)⟩,⟨powerIntervalFromScaled (786606416291679063/1000000000000000000:ℚ) (7016462227193,7020264074295), powerIntervalFromScaled (955116146571916347/1000000000000000000:ℚ) (9344565945458,9345534454704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048)⟩,⟨powerIntervalFromScaled (847429523026479063/1000000000000000000:ℚ) (7831901274732,7834827915918), powerIntervalFromScaled (1011537730825016347/1000000000000000000:ℚ) (10170522510459,10170785824562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28155782826932,28294915731084), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29340090931288,29490861695194)⟩,⟨powerIntervalFromScaled (1124246434324379063/1000000000000000000:ℚ) (11884105650448,11887247078823), powerIntervalFromScaled (1309908543639616347/1000000000000000000:ℚ) (14886939306416,14896011892134)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (25825989912606,25942937724517), powerIntervalFromScaled (6860360593/4282912000:ℚ) (26895298220660,27022308146744)⟩,⟨powerIntervalFromScaled (838571789360433111/1000000000000000000:ℚ) (7711357586029,7714422116523), powerIntervalFromScaled (126594659563435229/125000000000000000:ℚ) (10188600961499,10188892449978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520)⟩,⟨powerIntervalFromScaled (894469975892233111/1000000000000000000:ℚ) (8482069901586,8484205024415), powerIntervalFromScaled (132994966923135229/125000000000000000:ℚ) (10956855840073,10958389005762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29340090931288,29490861695194), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30549982866195,30712880294204)⟩,⟨powerIntervalFromScaled (1189981891228633111/1000000000000000000:ℚ) (12922349040116,12927422680213), powerIntervalFromScaled (172726811406685229/125000000000000000:ℚ) (16106960811916,16118720802778)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (26895298220660,27022308146744), powerIntervalFromScaled (167798991413/102789888000:ℚ) (27987351472019,28124848475728)⟩,⟨powerIntervalFromScaled (890335529842382837/1000000000000000000:ℚ) (8424258006817,8426466681747), powerIntervalFromScaled (107022818931917577/100000000000000000:ℚ) (11052136423445,11053829465212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246)⟩,⟨powerIntervalFromScaled (941053539360382837/1000000000000000000:ℚ) (9142179179161,9143432786509), powerIntervalFromScaled (111595090947097577/100000000000000000:ℚ) (11755083057770,11757993852376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30549982866195,30712880294204), powerIntervalFromScaled (2228523133/1284873600:ℚ) (31785507911480,31961026776897)⟩,⟨powerIntervalFromScaled (1255803994395882837/1000000000000000000:ℚ) (13989566538897,13996759738320), powerIntervalFromScaled (145384601943607577/100000000000000000:ℚ) (17359665622734,17374332621810)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (27987351472019,28124848475728), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29102192818263,29250607069624)⟩,⟨powerIntervalFromScaled (9418919145821721/10000000000000000:ℚ) (9154204822708,9155441679441), powerIntervalFromScaled (281880511592653119/250000000000000000:ℚ) (11935176722136,11938410037261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800)⟩,⟨powerIntervalFromScaled (9871737340540721/10000000000000000:ℚ) (9811239405591,9811525249461), powerIntervalFromScaled (291875896597053119/250000000000000000:ℚ) (12564180257014,12568572328354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (31785507911480,31961026776897), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33046714508725,33235355462639)⟩,⟨powerIntervalFromScaled (13217075585282721/10000000000000000:ℚ) (15085006557995,15094505322556), powerIntervalFromScaled (381499221418028119/250000000000000000:ℚ) (18644292048005,18662084262080)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29102192818263,29250607069624), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30239864687819,30399631485112)⟩,⟨powerIntervalFromScaled (248308875843496119/250000000000000000:ℚ) (9900304164385,9900455820056), powerIntervalFromScaled (592316177140063171/500000000000000000:ℚ) (12836816379225,12841725856728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739)⟩,⟨powerIntervalFromScaled (258206095141971119/250000000000000000:ℚ) (10487551407339,10488315863536), powerIntervalFromScaled (609305231371413171/500000000000000000:ℚ) (13383175379166,13389148285224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33046714508725,33235355462639), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34333650290815,34535919773968)⟩,⟨powerIntervalFromScaled (346921918105046119/250000000000000000:ℚ) (16207967949043,16219956943023), powerIntervalFromScaled (799130591582863171/500000000000000000:ℚ) (19960125800653,19981260041494)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30239864687819,30399631485112), powerIntervalFromScaled (351349668731/205579776000:ℚ) (30817275136197,30982883025109)⟩,⟨powerIntervalFromScaled (268998777074875871/250000000000000000:ℚ) (11140027605857,11141869241981), powerIntervalFromScaled (36957637126738869/31250000000000000:ℚ) (12805077770362,12809926554139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305)⟩,⟨powerIntervalFromScaled (277408392017650871/250000000000000000:ℚ) (11657131954054,11659869105856), powerIntervalFromScaled (37922568377351369/31250000000000000:ℚ) (13300891926466,13306702453036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34333650290815,34535919773968), powerIntervalFromScaled (4665436703/2569747200:ℚ) (34986781297244,35196056746174)⟩,⟨powerIntervalFromScaled (371343417149775871/250000000000000000:ℚ) (17917377797571,17933384274580), powerIntervalFromScaled (25061902502533497/15625000000000000:ℚ) (20065147478596,20086554317367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (30817275136197,30982883025109), powerIntervalFromScaled (44312500739/25697472000:ℚ) (31400408811088,31571968505097)⟩,⟨powerIntervalFromScaled (1102102160712508391/1000000000000000000:ℚ) (11540701578619,11543233971552), powerIntervalFromScaled (4841790857484771/4000000000000000:ℚ) (13251253176847,13256966122865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305), powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688)⟩,⟨powerIntervalFromScaled (1132668636964808391/1000000000000000000:ℚ) (12015560884030,12018939504317), powerIntervalFromScaled (4952637388521171/4000000000000000:ℚ) (13700816983666,13707423967940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (34986781297244,35196056746174), powerIntervalFromScaled (367743343/200761500:ℚ) (35646362109926,35862772267464)⟩,⟨powerIntervalFromScaled (1519052776817208391/1000000000000000000:ℚ) (18519376135459,18536858337614), powerIntervalFromScaled (6558112362431571/4000000000000000:ℚ) (20724370883480,20747507923909)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (31400408811088,31571968505097), powerIntervalFromScaled (119216781031/68526592000:ℚ) (31989270823631,32166893656342)⟩,⟨powerIntervalFromScaled (1128153995611511147/1000000000000000000:ℚ) (11945037736985,11948288832642), powerIntervalFromScaled (1238200854679016861/1000000000000000000:ℚ) (13701493967651,13708102315484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079)⟩,⟨powerIntervalFromScaled (1155583855497411147/1000000000000000000:ℚ) (12375569503491,12379608930645), powerIntervalFromScaled (1262680364852716861/1000000000000000000:ℚ) (14102619570567,14110044790132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (35646362109926,35862772267464), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36312398467750,36536072776908)⟩,⟨powerIntervalFromScaled (1552749325495311147/1000000000000000000:ℚ) (19128050474106,19147055307224), powerIntervalFromScaled (1675118766735616861/1000000000000000000:ℚ) (21390865398415,21415784453011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (31989270823631,32166893656342), powerIntervalFromScaled (180400340137/102789888000:ℚ) (32583866244247,32767664164962)⟩,⟨powerIntervalFromScaled (1154150012355009759/1000000000000000000:ℚ) (12352943098094,12356940515728), powerIntervalFromScaled (632951559684779091/500000000000000000:ℚ) (14155704836015,14163239483576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452)⟩,⟨powerIntervalFromScaled (1178378536942709759/1000000000000000000:ℚ) (12737057231947,12741776346938), powerIntervalFromScaled (643542228059279091/500000000000000000:ℚ) (14506195043389,14514459791280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36312398467750,36536072776908), powerIntervalFromScaled (11976177413/6424368000:ℚ) (36984896064052,37215964663031)⟩,⟨powerIntervalFromScaled (1586462776766909759/1000000000000000000:ℚ) (19743327714061,19763901914257), powerIntervalFromScaled (855366584588229091/500000000000000000:ℚ) (22064556521422,22091309234457)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (32583866244247,32767664164962), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33184200103319,33374285672666)⟩,⟨powerIntervalFromScaled (590044811824452063/500000000000000000:ℚ) (12764327135447,12769098168795), powerIntervalFromScaled (1293553834234853687/1000000000000000000:ℚ) (14613792859225,14622284363829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107)⟩,⟨powerIntervalFromScaled (600526004409152063/500000000000000000:ℚ) (13099925770322,13105342999781), powerIntervalFromScaled (1311370852178953687/1000000000000000000:ℚ) (14911441007764,14920566095405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (36984896064052,37215964663031), powerIntervalFromScaled (24160745263/12848736000:ℚ) (37663860547371,37902454264651)⟩,⟨powerIntervalFromScaled (810096302814702063/500000000000000000:ℚ) (20365136763672,20387326898003), powerIntervalFromScaled (1746370693433353687/1000000000000000000:ℚ) (22745371722689,22774009570683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33184200103319,33374285672666), powerIntervalFromScaled (30591779553/17131648000:ℚ) (33790277391850,33986763777492)⟩,⟨powerIntervalFromScaled (1205972255047944583/1000000000000000000:ℚ) (13179101647137,13184673265632), powerIntervalFromScaled (1321152339888726159/1000000000000000000:ℚ) (15075667375452,15085145954952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107), powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210)⟩,⟨powerIntervalFromScaled (1223603612368344583/1000000000000000000:ℚ) (13464078998820,13470212318146), powerIntervalFromScaled (1335538800060526159/1000000000000000000:ℚ) (15318257221274,15328262981446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (37663860547371,37902454264651), powerIntervalFromScaled (243691357/128487360:ℚ) (38349297522188,38595547871687)⟩,⟨powerIntervalFromScaled (1653938299453144583/1000000000000000000:ℚ) (20993408437565,21017260904702), powerIntervalFromScaled (1782030749308226159/1000000000000000000:ℚ) (23433240347605,23463814639843)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (33790277391850,33986763777492), powerIntervalFromScaled (370251691817/205579776000:ℚ) (34402103062114,34605104034515)⟩,⟨powerIntervalFromScaled (615898672241529963/500000000000000000:ℚ) (13597180634327,13603579484376), powerIntervalFromScaled (134869799121735469/100000000000000000:ℚ) (15541239869858,15551735403826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210), powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312)⟩,⟨powerIntervalFromScaled (623016351036629963/500000000000000000:ℚ) (13829422881942,13836289818437), powerIntervalFromScaled (135958756199705469/100000000000000000:ℚ) (15726545502616,15737451792455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38349297522188,38595547871687), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39041212549647,39295251725960)⟩,⟨powerIntervalFromScaled (843849678758429963/500000000000000000:ℚ) (21628075362309,21653636393236), powerIntervalFromScaled (181771276036185469/100000000000000000:ℚ) (24128093526531,24160655405605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (34402103062114,34605104034515), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35019682028280,35229311956543)⟩,⟨powerIntervalFromScaled (1257564341813471231/1000000000000000000:ℚ) (14018480188980,14025732595289), powerIntervalFromScaled (137619015685807789/100000000000000000:ℚ) (16010423869073,16021965900034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860)⟩,⟨powerIntervalFromScaled (1268338645184571231/1000000000000000000:ℚ) (14195865380021,14203483016045), powerIntervalFromScaled (138351641488977789/100000000000000000:ℚ) (16136209646813,16148035850840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39041212549647,39295251725960), powerIntervalFromScaled (12392958287/6424368000:ℚ) (39739611148252,40001572021963)⟩,⟨powerIntervalFromScaled (1721475290566771231/1000000000000000000:ℚ) (22269071888615,22296387547352), powerIntervalFromScaled (185341616340007789/100000000000000000:ℚ) (24829864090622,24864464533001)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35019682028280,35229311956543), powerIntervalFromScaled (749954395177/411159552000:ℚ) (35330630522736,35543618003295)⟩,⟨powerIntervalFromScaled (1301376782250181707/1000000000000000000:ℚ) (14744244064990,14753012118055), powerIntervalFromScaled (1372050717555378729/1000000000000000000:ℚ) (15939493207873,15950875661460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074)⟩,⟨powerIntervalFromScaled (1308624895131781707/1000000000000000000:ℚ) (14865441823240,14874468395394), powerIntervalFromScaled (1377570382033278729/1000000000000000000:ℚ) (16034096986136,16045692383503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (39739611148252,40001572021963), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40091243499777,40357215258638)⟩,⟨powerIntervalFromScaled (1773369694247381707/1000000000000000000:ℚ) (23265566631534,23295666006343), powerIntervalFromScaled (1853410443089678729/1000000000000000000:ℚ) (24829751137405,24864351249193)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (35330630522736,35543618003295), powerIntervalFromScaled (7383379729/4030976000:ℚ) (35643019167028,35859393014792)⟩,⟨powerIntervalFromScaled (41073986182685969/31250000000000000:ℚ) (14961692750535,14970925710117), powerIntervalFromScaled (692801152840552753/500000000000000000:ℚ) (16172080507981,16183988027098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696)⟩,⟨powerIntervalFromScaled (10311157219114461/7812500000000000:ℚ) (15053400607719,15062831097197), powerIntervalFromScaled (694649368385752753/500000000000000000:ℚ) (16235710545156,16247762606431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40091243499777,40357215258638), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40444498794555,40714514907619)⟩,⟨powerIntervalFromScaled (27975450867969547/15625000000000000:ℚ) (23596192753587,23627230355964), powerIntervalFromScaled (935557247481902753/500000000000000000:ℚ) (25180124970410,25215754330234)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (35643019167028,35859393014792), powerIntervalFromScaled (756255069539/411159552000:ℚ) (35956848564979,36176637668545)⟩,⟨powerIntervalFromScaled (26546872086294333/20000000000000000:ℚ) (15179914131945,15189618525412), powerIntervalFromScaled (279828014867745927/200000000000000000:ℚ) (16405509578555,16417949224954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696), powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066)⟩,⟨powerIntervalFromScaled (26620006189298333/20000000000000000:ℚ) (15241593102682,15251431619717), powerIntervalFromScaled (280199324198165927/200000000000000000:ℚ) (16437605425033,16450118637700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40444498794555,40714514907619), powerIntervalFromScaled (50197004459/25697472000:ℚ) (40799377710709,41073471730240)⟩,⟨powerIntervalFromScaled (36149831341348333/20000000000000000:ℚ) (23928384527342,23960371964444), powerIntervalFromScaled (377764696101645927/200000000000000000:ℚ) (25532171811286,25568842874452)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (35956848564979,36176637668545), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (670152428248837231/500000000000000000:ℚ) (15398898394742,15409080709336), powerIntervalFromScaled (353165987509383063/250000000000000000:ℚ) (16639770347575,16652749141793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (671070688115287231/500000000000000000:ℚ) (15430008433545,15440259033341), powerIntervalFromScaled (353165987509383063/250000000000000000:ℚ) (16639770347575,16652749141793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (40799377710709,41073471730240), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41155880923823,41434086485016)⟩,⟨powerIntervalFromScaled (912278885535337231/500000000000000000:ℚ) (24262134302373,24295083160528), powerIntervalFromScaled (476634333646083063/250000000000000000:ℚ) (25885883881412,25923609082914)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (4253796047/12848736000:ℚ) (970562044026,981350483301)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50279238005497577/100000000000000000:ℚ) (3624038677188,3629666624465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (739617643/2141456000:ℚ) (1061228746314,1072570935951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50279238005497577/100000000000000000:ℚ) (3624038677188,3629666624465)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (970562044026,981350483301), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1763292540544,1777854816662)⟩,⟨powerIntervalFromScaled (333567316433633111/1000000000000000000:ℚ) (1977552448218,1982458491671), powerIntervalFromScaled (306162707345415257/500000000000000000:ℚ) (4847806518177,4853175789279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956), powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092)⟩,⟨powerIntervalFromScaled (403489026290633111/1000000000000000000:ℚ) (2618982222095,2624352206368), powerIntervalFromScaled (332008477896565257/500000000000000000:ℚ) (5463897998810,5468949260027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1061228746314,1072570935951), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1950049656775,1965216414815)⟩,⟨powerIntervalFromScaled (314831156618333111/1000000000000000000:ℚ) (1815796138341,1820538383625), powerIntervalFromScaled (301629372231015257/500000000000000000:ℚ) (4742218309424,4747630468320)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1763292540544,1777854816662), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2253262384027,2269232576005)⟩,⟨powerIntervalFromScaled (240243834693260337/500000000000000000:ℚ) (3389240321923,3394851272038), powerIntervalFromScaled (308217605085825019/500000000000000000:ℚ) (4895914624263,4901263184732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349)⟩,⟨powerIntervalFromScaled (279157829326060337/500000000000000000:ℚ) (4230058599498,4235626260299), powerIntervalFromScaled (343019230180625019/500000000000000000:ℚ) (5733491335719,5738369291578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1950049656775,1965216414815), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2501397498439,2517879406694)⟩,⟨powerIntervalFromScaled (227811493158810337/500000000000000000:ℚ) (3133551789377,3139115857855), powerIntervalFromScaled (298879749274275019/500000000000000000:ℚ) (4678541937861,4683978229147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2253262384027,2269232576005), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2806744558896,2823696669496)⟩,⟨powerIntervalFromScaled (63557775178845631/125000000000000000:ℚ) (3684527915569,3690156411363), powerIntervalFromScaled (160284434679807311/250000000000000000:ℚ) (5188280028313,5193487440954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349), powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024)⟩,⟨powerIntervalFromScaled (74184675809745631/125000000000000000:ℚ) (4629151811184,4634605909421), powerIntervalFromScaled (179678453027257311/250000000000000000:ℚ) (6141144554649,6145723943764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2501397498439,2517879406694), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779)⟩,⟨powerIntervalFromScaled (59571491375308131/125000000000000000:ℚ) (3348546219491,3354151741598), powerIntervalFromScaled (154081056819507311/250000000000000000:ℚ) (4894613477685,4899962607837)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2806744558896,2823696669496), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3107534275145,3124795058750)⟩,⟨powerIntervalFromScaled (138041875142060241/250000000000000000:ℚ) (4161476366041,4167057891321), powerIntervalFromScaled (619046524456769039/1000000000000000000:ℚ) (4926561445233,4931896435060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024), powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848)⟩,⟨powerIntervalFromScaled (160124383514610241/250000000000000000:ℚ) (5180634103648,5185845534518), powerIntervalFromScaled (703885678053269039/1000000000000000000:ℚ) (5955031934366,5959752933352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3464774035784,3482222775526)⟩,⟨powerIntervalFromScaled (129106182222660241/250000000000000000:ℚ) (3770020495571,3775647183069), powerIntervalFromScaled (587188500597669039/1000000000000000000:ℚ) (4556922151892,4562400839058)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3107534275145,3124795058750), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3424471699205,3441908327475)⟩,⟨powerIntervalFromScaled (276898149332218441/500000000000000000:ℚ) (4179610257068,4185188283280), powerIntervalFromScaled (619851636654369547/1000000000000000000:ℚ) (4936022811419,4941353552744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848), powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133)⟩,⟨powerIntervalFromScaled (322625525249318441/500000000000000000:ℚ) (5237491714842,5242672853910), powerIntervalFromScaled (708046124571269547/1000000000000000000:ℚ) (6007064403567,6011746695066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3464774035784,3482222775526), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3822680483292,3840142123145)⟩,⟨powerIntervalFromScaled (256986459548718441/500000000000000000:ℚ) (3743628377518,3749255942671), powerIntervalFromScaled (584127660590469547/1000000000000000000:ℚ) (4521900449162,4527390430489)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3424471699205,3441908327475), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3757638820170,3775110381327)⟩,⟨powerIntervalFromScaled (11029160282748403/20000000000000000:ℚ) (4153585400087,4159168410303), powerIntervalFromScaled (77085876469983201/125000000000000000:ℚ) (4898867121474,4904214387287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582)⟩,⟨powerIntervalFromScaled (12916889798238403/20000000000000000:ℚ) (5244603989002,5249781272314), powerIntervalFromScaled (88506000524458201/125000000000000000:ℚ) (6007087944002,6011770217833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3822680483292,3840142123145), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4199139004386,4216442883861)⟩,⟨powerIntervalFromScaled (10146495277680403/20000000000000000:ℚ) (3672367128899,3677995637157), powerIntervalFromScaled (72108266668895701/125000000000000000:ℚ) (4439164657515,4444679668011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3757638820170,3775110381327), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4107114405912,4124472190341)⟩,⟨powerIntervalFromScaled (272580887742898771/500000000000000000:ℚ) (4083770247534,4089365392461), powerIntervalFromScaled (304781792894849861/500000000000000000:ℚ) (4815563539740,4820946283605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582), powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326)⟩,⟨powerIntervalFromScaled (321142152443648771/500000000000000000:ℚ) (5201982484169,5207182652582), powerIntervalFromScaled (351949535290999861/500000000000000000:ℚ) (5955199193144,5959920068814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4199139004386,4216442883861), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4594240692676,4611207090246)⟩,⟨powerIntervalFromScaled (248244142747648771/500000000000000000:ℚ) (3557163034989,3562788578050), powerIntervalFromScaled (282706783684049861/500000000000000000:ℚ) (4309683532371,4315232965979)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4107114405912,4124472190341), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4472974260595,4490062024808)⟩,⟨powerIntervalFromScaled (534918061698032831/1000000000000000000:ℚ) (3971003266169,3976614144120), powerIntervalFromScaled (598493977422681887/1000000000000000000:ℚ) (4687030473116,4692463623495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303)⟩,⟨powerIntervalFromScaled (634578481348532831/1000000000000000000:ℚ) (5110115797000,5115363471765), powerIntervalFromScaled (695608987903281887/1000000000000000000:ℚ) (5851955125332,5856750747481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4594240692676,4611207090246), powerIntervalFromScaled (37032601337/51394944000:ℚ) (5008073175834,5024513619289)⟩,⟨powerIntervalFromScaled (481472902249932831/1000000000000000000:ℚ) (3399504243052,3405116443891), powerIntervalFromScaled (549781348746281887/1000000000000000000:ℚ) (4134956602687,4140543027523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4472974260595,4490062024808), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4855291451973,4871945663380)⟩,⟨powerIntervalFromScaled (520738845757882227/1000000000000000000:ℚ) (3816604056940,3822228507300), powerIntervalFromScaled (291746342978230749/500000000000000000:ℚ) (4514646081542,4520138350610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756)⟩,⟨powerIntervalFromScaled (622736660720282227/1000000000000000000:ℚ) (4969974538211,4975289806177), powerIntervalFromScaled (341594750494780749/500000000000000000:ℚ) (5698378216041,5703279860907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (5008073175834,5024513619289), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5440720884273,5456438438262)⟩,⟨powerIntervalFromScaled (462289568269682227/1000000000000000000:ℚ) (3201469555019,3207049085409), powerIntervalFromScaled (264991397216280749/500000000000000000:ℚ) (3917038606754,3922655290319)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4855291451973,4871945663380), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5669577621927,5684846096569)⟩,⟨powerIntervalFromScaled (461171830149567579/1000000000000000000:ℚ) (3190049516872,3195626602794), powerIntervalFromScaled (145412156559837333/250000000000000000:ℚ) (4493599644936,4499098450299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756), powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760)⟩,⟨powerIntervalFromScaled (567234327030467579/1000000000000000000:ℚ) (4330186033545,4335730408150), powerIntervalFromScaled (170931736753412333/250000000000000000:ℚ) (5704996854625,5709894059459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5440720884273,5456438438262), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147)⟩,⟨powerIntervalFromScaled (392013084891767579/1000000000000000000:ℚ) (2509771394739,2515081225519), powerIntervalFromScaled (130776420752337333/250000000000000000:ℚ) (3842239290872,3847862138658)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5669577621927,5684846096569), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9598082473086,9599948674424)⟩,⟨powerIntervalFromScaled (53169092381085161/500000000000000000:ℚ) (365769871159,367624564668), powerIntervalFromScaled (280366118903762769/500000000000000000:ℚ) (4257114188745,4262675910990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (110127976142335161/500000000000000000:ℚ) (1071608279363,1075273539886), powerIntervalFromScaled (333481566119512769/500000000000000000:ℚ) (5499722715141,5504752096407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (245705744264512769/500000000000000000:ℚ) (3503599845805,3509222078543)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9598082473086,9599948674424), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14595893640481,14622200710806)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1672650355403/5000000000000:ℚ) (1985983868467,1990897879594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16488387753338,16527698201325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210031928053/400000000000:ℚ) (3863663484529,3869284792348)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14595893640481,14622200710806), powerIntervalFromScaled (15788353/12092928:ℚ) (17506174678785,17552917483259)⟩,⟨powerIntervalFromScaled (188133628226932831/1000000000000000000:ℚ) (849130137928,852337623155), powerIntervalFromScaled (141772379940637333/250000000000000000:ℚ) (4328554295613,4334099078294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16513746239175,16553238281135)⟩,⟨powerIntervalFromScaled (80370801901032831/1000000000000000000:ℚ) (241944938095,243325454898), powerIntervalFromScaled (116780399887537333/250000000000000000:ℚ) (3250990044590,3256579457013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16488387753338,16527698201325), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19796563463017,19861046989282)⟩,⟨powerIntervalFromScaled (377383039512632831/1000000000000000000:ℚ) (2372740138723,2377964166899), powerIntervalFromScaled (199475617591212333/250000000000000000:ℚ) (7165710244233,7169362256845)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17506174678785,17552917483259), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19065475155442,19124150197319)⟩,⟨powerIntervalFromScaled (8484130402972403/20000000000000000:ℚ) (2819896804267,2825359456677), powerIntervalFromScaled (321181243769299861/500000000000000000:ℚ) (5202917258882,5208116931086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16513746239175,16553238281135), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18129525292170,18180961374580)⟩,⟨powerIntervalFromScaled (6499273523752403/20000000000000000:ℚ) (1902721428036,1907554318101), powerIntervalFromScaled (274021802632349861/500000000000000000:ℚ) (4115677719125,4121267542654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19796563463017,19861046989282), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21569729368090,21648830132740)⟩,⟨powerIntervalFromScaled (13064907971436403/20000000000000000:ℚ) (5333563655550,5338691472857), powerIntervalFromScaled (447415240540349861/500000000000000000:ℚ) (8487116882577,8489245555690)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19065475155442,19124150197319), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20694596778090,20766392089501)⟩,⟨powerIntervalFromScaled (128953630496860241/250000000000000000:ℚ) (3763446430888,3769073363497), powerIntervalFromScaled (751864273118969547/1000000000000000000:ℚ) (6563843741155,6568069891617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18129525292170,18180961374580), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (105554883915060241/250000000000000000:ℚ) (2800420446564,2805875100116), powerIntervalFromScaled (664142844186369547/1000000000000000000:ℚ) (5465427222814,5470477557372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21569729368090,21648830132740), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23422718774081,23517842724565)⟩,⟨powerIntervalFromScaled (191559985813060241/250000000000000000:ℚ) (6749947588193,6754004867755), powerIntervalFromScaled (1027009336625369547/1000000000000000000:ℚ) (10400635720075,10401261303260)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20694596778090,20766392089501), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22393812755691,22479948862237)⟩,⟨powerIntervalFromScaled (75613943273670631/125000000000000000:ℚ) (4761410482445,4766815110721), powerIntervalFromScaled (214769715836407311/250000000000000000:ℚ) (7991350750547,7994090652887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392)⟩,⟨powerIntervalFromScaled (64737358029108131/125000000000000000:ℚ) (3785917355839,3791543378267), powerIntervalFromScaled (194727628715282311/250000000000000000:ℚ) (6915362957576,6919263552700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23422718774081,23517842724565), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25355845640476,25468436271133)⟩,⟨powerIntervalFromScaled (109715468223558131/125000000000000000:ℚ) (8248697826427,8251126130103), powerIntervalFromScaled (289481901058807311/250000000000000000:ℚ) (12412583102599,12416691388146)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22393812755691,22479948862237), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23269788954703,23363563038053)⟩,⟨powerIntervalFromScaled (36716499759469309/50000000000000000:ℚ) (6339134512785,6343553800742), powerIntervalFromScaled (436870384015675019/500000000000000000:ℚ) (8193501780025,8195997961691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392), powerIntervalFromScaled (296642737/201548800:ℚ) (22516057851838,22603250123154)⟩,⟨powerIntervalFromScaled (32742025851349309/50000000000000000:ℚ) (5352800275982,5357917097329), powerIntervalFromScaled (398854738270725019/500000000000000000:ℚ) (7163151833728,7166806455084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25355845640476,25468436271133), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26352555787858,26474432486239)⟩,⟨powerIntervalFromScaled (51526664183394309/50000000000000000:ℚ) (10453279318661,10453988882833), powerIntervalFromScaled (592413856424975019/500000000000000000:ℚ) (12839936713423,12844852164444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23269788954703,23363563038053), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24163387034565,24265115966932)⟩,⟨powerIntervalFromScaled (389504911228660337/500000000000000000:ℚ) (6916664521386,6920563859490), powerIntervalFromScaled (461711185275993767/500000000000000000:ℚ) (8890463173612,8892061805810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22516057851838,22603250123154), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440)⟩,⟨powerIntervalFromScaled (351818356085410337/500000000000000000:ℚ) (5951922884956,5956646174866), powerIntervalFromScaled (425884794851393767/500000000000000000:ℚ) (7891184414361,7894042199820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26352555787858,26474432486239), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27369413229675,27500950433297)⟩,⟨powerIntervalFromScaled (543643252886410337/500000000000000000:ℚ) (11312761772154,11314898534852), powerIntervalFromScaled (623502908594243767/500000000000000000:ℚ) (13845344863715,13852244111447)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24163387034565,24265115966932), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25074638646105,25184643093996)⟩,⟨powerIntervalFromScaled (411512385846428021/500000000000000000:ℚ) (7501244802260,7504542773247), powerIntervalFromScaled (486232964246515257/500000000000000000:ℚ) (9596222217198,9596826905217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563)⟩,⟨powerIntervalFromScaled (376002765728378021/500000000000000000:ℚ) (6565664258000,6569888795191), powerIntervalFromScaled (452716959874865257/500000000000000000:ℚ) (8635994563717,8637930931012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27369413229675,27500950433297), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28406454323947,28548030853066)⟩,⟨powerIntervalFromScaled (571813695601928021/500000000000000000:ℚ) (12187301564486,12190993386074), powerIntervalFromScaled (654402352200015257/500000000000000000:ℚ) (14868452518446,14877485531870)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25074638646105,25184643093996), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25536894279236,25651157905721)⟩,⟨powerIntervalFromScaled (178112724553655289/200000000000000000:ℚ) (8427444101359,8429648738464), powerIntervalFromScaled (194751800946247513/200000000000000000:ℚ) (9615064341864,9615641380965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563), powerIntervalFromScaled (31740772859/20557977600:ℚ) (24896478840358,25004852633753)⟩,⟨powerIntervalFromScaled (164827295336515289/200000000000000000:ℚ) (7516206883320,7519488525351), powerIntervalFromScaled (181825695506887513/200000000000000000:ℚ) (8688063881596,8689932062344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28406454323947,28548030853066), powerIntervalFromScaled (170474092199/102789888000:ℚ) (28932554943485,29079294545338)⟩,⟨powerIntervalFromScaled (244749038110495289/200000000000000000:ℚ) (13466375264207,13472513147405), powerIntervalFromScaled (263314533738587513/200000000000000000:ℚ) (14998704944776,15008017521548)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25536894279236,25651157905721), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26003574937502,26122179307670)⟩,⟨powerIntervalFromScaled (456295848203038767/500000000000000000:ℚ) (8736964409284,8738768119220), powerIntervalFromScaled (997259331383368239/1000000000000000000:ℚ) (9959568923678,9959630610514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (24896478840358,25004852633753), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105)⟩,⟨powerIntervalFromScaled (424275076259138767/500000000000000000:ℚ) (7847194699371,7850103643046), powerIntervalFromScaled (935091145826868239/1000000000000000000:ℚ) (9056801949315,9058173783064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (28932554943485,29079294545338), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29463714848604,29615713843453)⟩,⟨powerIntervalFromScaled (626078881415488767/500000000000000000:ℚ) (13929738397195,13936809377054), powerIntervalFromScaled (1346612784961668239/1000000000000000000:ℚ) (15505836979484,15516254422522)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26003574937502,26122179307670), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26474684438603,26597711576904)⟩,⟨powerIntervalFromScaled (934449686160167093/1000000000000000000:ℚ) (9047632109866,9049016568712), powerIntervalFromScaled (1020593531810616347/1000000000000000000:ℚ) (10305010933340,10305485015496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105), powerIntervalFromScaled (32334058333/20557977600:ℚ) (25883776481065,26001262698552)⟩,⟨powerIntervalFromScaled (872853563805267093/1000000000000000000:ℚ) (8181223206215,8183734410538), powerIntervalFromScaled (960948643975416347/1000000000000000000:ℚ) (9428924710242,9429772400628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29463714848604,29615713843453), powerIntervalFromScaled (57813506523/34263296000:ℚ) (29999938424058,30157293662677)⟩,⟨powerIntervalFromScaled (1280463677270367093/1000000000000000000:ℚ) (14396344226062,14404378732543), powerIntervalFromScaled (1376551740387916347/1000000000000000000:ℚ) (16016624530153,16028180534101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26474684438603,26597711576904), powerIntervalFromScaled (164808693649/102789888000:ℚ) (26950226570850,27077758957925)⟩,⟨powerIntervalFromScaled (956136595491479063/1000000000000000000:ℚ) (9359307628097,9360255107800), powerIntervalFromScaled (521880233764128977/500000000000000000:ℚ) (10651638279342,10652667915979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (25883776481065,26001262698552), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048)⟩,⟨powerIntervalFromScaled (897045799737679063/1000000000000000000:ℚ) (8518152030992,8520240942566), powerIntervalFromScaled (493349964220278977/500000000000000000:ℚ) (9804288790389,9804585054535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (29999938424058,30157293662677), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30541230020689,30704038880685)⟩,⟨powerIntervalFromScaled (1308661994036979063/1000000000000000000:ℚ) (14866062984823,14875090885853), powerIntervalFromScaled (703194229902128977/500000000000000000:ℚ) (16530933416727,16543661090436)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (26950226570850,27077758957925), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27430205093635,27562325663189)⟩,⟨powerIntervalFromScaled (977651452221617981/1000000000000000000:ℚ) (9671855238331,9672348601989), powerIntervalFromScaled (133344878518997729/125000000000000000:ℚ) (10999372346167,11000976696082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048), powerIntervalFromScaled (10975781269/6852659200:ℚ) (26891204202636,27018175209305)⟩,⟨powerIntervalFromScaled (921125972929017981/1000000000000000000:ℚ) (8857845262226,8859487813616), powerIntervalFromScaled (126542997845447729/125000000000000000:ℚ) (10182473170512,10182755103615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30541230020689,30704038880685), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31087593955983,31255954338170)⟩,⟨powerIntervalFromScaled (1336751797205517981/1000000000000000000:ℚ) (15338768087696,15348818692374), powerIntervalFromScaled (179515236956260229/125000000000000000:ℚ) (17048632603236,17062564472656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27430205093635,27562325663189), powerIntervalFromScaled (20948901401/12848736000:ℚ) (27914623737896,28051415873627)⟩,⟨powerIntervalFromScaled (998993307463333111/1000000000000000000:ℚ) (9985142863216,9985165560224), powerIntervalFromScaled (1089588130147845817/1000000000000000000:ℚ) (11348076408838,11350274008786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (26891204202636,27018175209305), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520)⟩,⟨powerIntervalFromScaled (945093218363433111/1000000000000000000:ℚ) (9200171164376,9201343772211), powerIntervalFromScaled (1037879816337145817/1000000000000000000:ℚ) (10563302197308,10564188588626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31087593955983,31255954338170), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31639034514601,31813044839429)⟩,⟨powerIntervalFromScaled (1364732193698133111/1000000000000000000:ℚ) (15814335970698,15825438032562), powerIntervalFromScaled (1465751026728045817/1000000000000000000:ℚ) (17569594045341,17584762056480)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (27914623737896,28051415873627), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28158499263830,28297658591326)⟩,⟨powerIntervalFromScaled (1033875526059155781/1000000000000000000:ℚ) (10503287361964,10504077079284), powerIntervalFromScaled (108750920087897577/100000000000000000:ℚ) (11316177115168,11318319754170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520), powerIntervalFromScaled (889928211/548212736:ℚ) (27660007420736,27794339040871)⟩,⟨powerIntervalFromScaled (982660983853555781/1000000000000000000:ℚ) (9745102991736,9745487681222), powerIntervalFromScaled (103717724583347577/100000000000000000:ℚ) (10552764376590,10553633755285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31639034514601,31813044839429), powerIntervalFromScaled (357263534933/205579776000:ℚ) (31916659857767,32093532223007)⟩,⟨powerIntervalFromScaled (1406316603729655781/1000000000000000000:ℚ) (16529688534557,16542413342285), powerIntervalFromScaled (146709656404707577/100000000000000000:ℚ) (17593371734687,17608596736890)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28158499263830,28297658591326), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28403486206569,28545033739130)⟩,⟨powerIntervalFromScaled (1044548787210877361/1000000000000000000:ℚ) (10663497975964,10664546929974), powerIntervalFromScaled (219732186343097591/200000000000000000:ℚ) (11487627772888,11490067424962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (27660007420736,27794339040871), powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081)⟩,⟨powerIntervalFromScaled (994699602901477361/1000000000000000000:ℚ) (9921854878219,9921973880602), powerIntervalFromScaled (209944135862117591/200000000000000000:ℚ) (10741410481028,10742586842832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (31916659857767,32093532223007), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32195555948903,32375315152940)⟩,⟨powerIntervalFromScaled (1420364846604577361/1000000000000000000:ℚ) (16773641748412,16786930923048), powerIntervalFromScaled (296337814619297591/200000000000000000:ℚ) (17851906490692,17867754326235)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28403486206569,28545033739130), powerIntervalFromScaled (39924258677/24185856000:ℚ) (28649585024677,28793541831008)⟩,⟨powerIntervalFromScaled (1055178385735492759/1000000000000000000:ℚ) (10823826174391,10825138251109), powerIntervalFromScaled (1109769596606604847/1000000000000000000:ℚ) (11659238314543,11661979187150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28178852537475,28318209885558)⟩,⟨powerIntervalFromScaled (1006709629212592759/1000000000000000000:ℚ) (10099052537989,10099204953009), powerIntervalFromScaled (1062236402061604847/1000000000000000000:ℚ) (10930707675924,10932197188056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32195555948903,32375315152940), powerIntervalFromScaled (120076654101/68526592000:ℚ) (32475723314591,32658394219785)⟩,⟨powerIntervalFromScaled (1434385359968892759/1000000000000000000:ℚ) (17018256265852,17032116804760), powerIntervalFromScaled (1496254835484304847/1000000000000000000:ℚ) (18111173621279,18127651825848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (28649585024677,28793541831008), powerIntervalFromScaled (170373728767/102789888000:ℚ) (28896796175023,29043183379045)⟩,⟨powerIntervalFromScaled (1065764210244082837/1000000000000000000:ℚ) (10984256686479,10985835699732), powerIntervalFromScaled (224167014050077931/200000000000000000:ℚ) (11830992943563,11834039169021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28178852537475,28318209885558), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246)⟩,⟨powerIntervalFromScaled (1018690961523882837/1000000000000000000:ℚ) (10276708593942,10277138096329), powerIntervalFromScaled (214944860014097931/200000000000000000:ℚ) (11120640528920,11122449296313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (32475723314591,32658394219785), powerIntervalFromScaled (90428293997/51394944000:ℚ) (32757162479457,32942770011927)⟩,⟨powerIntervalFromScaled (1448378039235482837/1000000000000000000:ℚ) (17263517608147,17277956439901), powerIntervalFromScaled (302158746707717931/200000000000000000:ℚ) (18371158209359,18388274247894)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (28896796175023,29043183379045), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29145120112790,29293958893466)⟩,⟨powerIntervalFromScaled (269076537650315117/250000000000000000:ℚ) (11144774429622,11146624121372), powerIntervalFromScaled (282964307188703119/250000000000000000:ℚ) (12002876050706,12006231686497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246), powerIntervalFromScaled (67931186773/41115955200:ℚ) (28702750584522,28847229212643)⟩,⟨powerIntervalFromScaled (257660874943190117/250000000000000000:ℚ) (10454927194669,10455639394229), powerIntervalFromScaled (271796065168128119/250000000000000000:ℚ) (11311193810618,11313327876073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (32757162479457,32942770011927), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33039873966185,33228443115602)⟩,⟨powerIntervalFromScaled (365585695261165117/250000000000000000:ℚ) (17509411454031,17524435438628), powerIntervalFromScaled (381326412742103119/250000000000000000:ℚ) (18631845494958,18649606761849)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29145120112790,29293958893466), powerIntervalFromScaled (343529975093/205579776000:ℚ) (29394557291494,29545868882641)⟩,⟨powerIntervalFromScaled (1086804097899344283/1000000000000000000:ℚ) (11305364505094,11307488545769), powerIntervalFromScaled (571417974803957717/500000000000000000:ℚ) (12174872209859,12178541238944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (28702750584522,28847229212643), powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820)⟩,⟨powerIntervalFromScaled (1042567145072544283/1000000000000000000:ℚ) (10633693686316,10634694132859), powerIntervalFromScaled (549808086262907717/500000000000000000:ℚ) (11502352489046,11504817833379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33039873966185,33228443115602), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33323858295536,33515414114907)⟩,⟨powerIntervalFromScaled (1476279483238844283/1000000000000000000:ℚ) (17755923636197,17771539565274), powerIntervalFromScaled (769895236417257717/500000000000000000:ℚ) (18893220871756,18911634691040)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (29394557291494,29545868882641), powerIntervalFromScaled (137968493549/82231910400:ℚ) (29645108162994,29798913853105)⟩,⟨powerIntervalFromScaled (548628972216991747/500000000000000000:ℚ) (11466012193950,11468414182770), powerIntervalFromScaled (18027673619531901/15625000000000000:ℚ) (12346966174029,12350952505163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29231705996296,29381401992445)⟩,⟨powerIntervalFromScaled (527230899843791747/500000000000000000:ℚ) (10812993609469,10814287792976), powerIntervalFromScaled (17375311337250651/15625000000000000:ℚ) (11694101724345,11696904266547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33323858295536,33515414114907), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33609115986359,33803683591824)⟩,⟨powerIntervalFromScaled (745094022419091747/500000000000000000:ℚ) (18003040137921,18019254734971), powerIntervalFromScaled (48570252672560677/31250000000000000:ℚ) (19155269883772,19174343509330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (29645108162994,29798913853105), powerIntervalFromScaled (86578123163/51394944000:ℚ) (29896773177504,30053094309573)⟩,⟨powerIntervalFromScaled (11076675836796721/10000000000000000:ℚ) (11626702953061,11629386418373), powerIntervalFromScaled (1164662595047255831/1000000000000000000:ℚ) (12519142871477,12523450339528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29231705996296,29381401992445), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800)⟩,⟨powerIntervalFromScaled (10663273670098721/10000000000000000:ℚ) (10992812693903,10994406044703), powerIntervalFromScaled (1124395411069955831/1000000000000000000:ℚ) (11886426863686,11889572461081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33609115986359,33803683591824), powerIntervalFromScaled (45955753841/25697472000:ℚ) (33895647555607,34093252126227)⟩,⟨powerIntervalFromScaled (15040683660161721/10000000000000000:ℚ) (18250747089788,18267567010376), powerIntervalFromScaled (1568678376712655831/1000000000000000000:ℚ) (19417978222138,19437718837892)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (29896773177504,30053094309573), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30149552783608,30308410754948)⟩,⟨powerIntervalFromScaled (279508227566563119/250000000000000000:ℚ) (11787422411302,11790390810910), powerIntervalFromScaled (587755140631863171/500000000000000000:ℚ) (12691387401974,12696019768237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800), powerIntervalFromScaled (69117757721/41115955200:ℚ) (29765723172497,29920733156800)⟩,⟨powerIntervalFromScaled (269540937884013119/250000000000000000:ℚ) (11173136853544,11175034742486), powerIntervalFromScaled (568371260724463171/500000000000000000:ℚ) (12079313436379,12082807884784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (33895647555607,34093252126227), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34183453518353,34384120295908)⟩,⟨powerIntervalFromScaled (379480087019138119/250000000000000000:ℚ) (18499030766537,18516462598518), powerIntervalFromScaled (791540617679863171/500000000000000000:ℚ) (19681331722000,19701746442114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30149552783608,30308410754948), powerIntervalFromScaled (349095010211/205579776000:ℚ) (30403447428269,30564863690339)⟩,⟨powerIntervalFromScaled (1128353819956733883/1000000000000000000:ℚ) (11948156365892,11951413087391), powerIntervalFromScaled (1186314053037024631/1000000000000000000:ℚ) (12863685033214,12868645985737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (29765723172497,29920733156800), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014)⟩,⟨powerIntervalFromScaled (1089970858845633883/1000000000000000000:ℚ) (11353952181645,11356159920277), powerIntervalFromScaled (1149061150404524631/1000000000000000000:ℚ) (12272747149199,12276596183091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34183453518353,34384120295908), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34472534387802,34676288676586)⟩,⟨powerIntervalFromScaled (1531743893431233883/1000000000000000000:ℚ) (18747877584020,18765927847756), powerIntervalFromScaled (1597456551661724631/1000000000000000000:ℚ) (19945316359511,19966412228590)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (30403447428269,30564863690339), powerIntervalFromScaled (700972537981/411159552000:ℚ) (30658457556845,30822453615073)⟩,⟨powerIntervalFromScaled (569315104812255489/500000000000000000:ℚ) (12108890778843,12112439139956), powerIntervalFromScaled (47882951774108467/40000000000000000:ℚ) (13036021197348,13041314351251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30304806478671,30465227599683)⟩,⟨powerIntervalFromScaled (550874297789255489/500000000000000000:ℚ) (11535244946139,11537767786889), powerIntervalFromScaled (46454047712548467/40000000000000000:ℚ) (12466713881881,12470923174564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34472534387802,34676288676586), powerIntervalFromScaled (372095671783/205579776000:ℚ) (34762890675307,34969757841924)⟩,⟨powerIntervalFromScaled (772769452788905489/500000000000000000:ℚ) (18997274096243,19015949244822), powerIntervalFromScaled (64472168681512467/40000000000000000:ℚ) (20209918248920,20231702242211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (30658457556845,30822453615073), powerIntervalFromScaled (35187752777/20557977600:ℚ) (30914583613100,31081181026712)⟩,⟨powerIntervalFromScaled (287215494308046119/250000000000000000:ℚ) (12269611773556,12273455022468), powerIntervalFromScaled (1207789390420664969/1000000000000000000:ℚ) (13208381487645,13214010385442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30304806478671,30465227599683), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739)⟩,⟨powerIntervalFromScaled (278374217353696119/250000000000000000:ℚ) (11717001585198,11719844721555), powerIntervalFromScaled (1173612544723364969/1000000000000000000:ℚ) (12661199682805,12665774846575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (34762890675307,34969757841924), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35054522890382,35264528363547)⟩,⟨powerIntervalFromScaled (389826322269596119/250000000000000000:ℚ) (19247206992516,19266513411968), powerIntervalFromScaled (1626124124104164969/1000000000000000000:ℚ) (20475123639769,20497602663362)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (30914583613100,31081181026712), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31171826039213,31341046421061)⟩,⟨powerIntervalFromScaled (231809804362134239/200000000000000000:ℚ) (12430305631528,12434446947225), powerIntervalFromScaled (38076897739088869/31250000000000000:ℚ) (13380751655250,13386719767175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739), powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823)⟩,⟨powerIntervalFromScaled (225043117810734239/200000000000000000:ℚ) (11899208702953,11902377269651), powerIntervalFromScaled (37057659478970119/31250000000000000:ℚ) (12856190764833,12861137351157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35054522890382,35264528363547), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35347431540717,35560600811054)⟩,⟨powerIntervalFromScaled (314608589907774239/200000000000000000:ℚ) (19497663094692,19517607104210), powerIntervalFromScaled (25631502603908497/15625000000000000:ℚ) (20740918914165,20764099805192)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31171826039213,31341046421061), powerIntervalFromScaled (354660045329/205579776000:ℚ) (31430185275794,31602050292182)⟩,⟨powerIntervalFromScaled (292297810859725871/250000000000000000:ℚ) (12590958789177,12595401281784), powerIntervalFromScaled (1229087693630556721/1000000000000000000:ℚ) (13553117606077,13559428330409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305)⟩,⟨powerIntervalFromScaled (284226166048625871/250000000000000000:ℚ) (12081853065393,12085352138603), powerIntervalFromScaled (1198048766942856721/1000000000000000000:ℚ) (13051673501326,13056997001009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35347431540717,35560600811054), powerIntervalFromScaled (188272656419/102789888000:ℚ) (35641617132192,35857975752037)⟩,⟨powerIntervalFromScaled (396687948397325871/250000000000000000:ℚ) (19748629354505,19769217206661), powerIntervalFromScaled (1654680239616056721/1000000000000000000:ℚ) (21007290584148,21031180110990)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (31430185275794,31602050292182), powerIntervalFromScaled (712102608217/411159552000:ℚ) (31689661761894,31864193132411)⟩,⟨powerIntervalFromScaled (589644271612057941/500000000000000000:ℚ) (12751557834782,12756304545899), powerIntervalFromScaled (4958680708410371/4000000000000000:ℚ) (13725465397805,13732122061194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31398188775685,31569725711301)⟩,⟨powerIntervalFromScaled (574282002758357941/500000000000000000:ℚ) (12264921596410,12268756193922), powerIntervalFromScaled (4840893739966371/4000000000000000:ℚ) (13247634422295,13253340265659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (35641617132192,35857975752037), powerIntervalFromScaled (126009508841/68526592000:ℚ) (35937080168887,36156653752092)⟩,⟨powerIntervalFromScaled (800215864431957941/500000000000000000:ℚ) (20000092850973,20021330731941), powerIntervalFromScaled (6675664956282771/4000000000000000:ℚ) (21274225289136,21298830151620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (31689661761894,31864193132411), powerIntervalFromScaled (44680320361/25697472000:ℚ) (31950255935017,32127475432366)⟩,⟨powerIntervalFromScaled (1189340823282208391/1000000000000000000:ℚ) (12912089505507,12917143408553), powerIntervalFromScaled (9767250530806579/7812500000000000:ℚ) (13897781236960,13904787094755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31398188775685,31569725711301), powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688)⟩,⟨powerIntervalFromScaled (1160193524661308391/1000000000000000000:ℚ) (12448401374002,12452576455415), powerIntervalFromScaled (19099515749616283/15625000000000000:ℚ) (13444060210704,13450153767762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (35937080168887,36156653752092), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36233821153101,36456635374836)⟩,⟨powerIntervalFromScaled (1614082663981508391/1000000000000000000:ℚ) (20252040787891,20273934817658), powerIntervalFromScaled (26298813471722533/15625000000000000:ℚ) (21541709793457,21567036623063)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (31950255935017,32127475432366), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32211968231129,32391897680965)⟩,⟨powerIntervalFromScaled (299836996680000321/250000000000000000:ℚ) (13072540684564,13077904685114), powerIntervalFromScaled (1260701257141316861/1000000000000000000:ℚ) (14070051476114,14077409712691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688), powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127)⟩,⟨powerIntervalFromScaled (292948283553250321/250000000000000000:ℚ) (12632279626619,12636800093536), powerIntervalFromScaled (1234485387457516861/1000000000000000000:ℚ) (13640937698905,13647424279545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36233821153101,36456635374836), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36531840585360,36757921181921)⟩,⟨powerIntervalFromScaled (406926127132100321/250000000000000000:ℚ) (20504460491421,20527016724015), powerIntervalFromScaled (1697303607236916861/1000000000000000000:ℚ) (21809730983944,21835786344007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32211968231129,32391897680965), powerIntervalFromScaled (360225080447/205579776000:ℚ) (32474799084674,32657460365430)⟩,⟨powerIntervalFromScaled (1209309937615611147/1000000000000000000:ℚ) (13232898398423,13238575334548), powerIntervalFromScaled (317787409194337579/250000000000000000:ℚ) (14242262611157,14249976340248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079)⟩,⟨powerIntervalFromScaled (1183362747681611147/1000000000000000000:ℚ) (12816543729635,12821414425853), powerIntervalFromScaled (311643119010562579/250000000000000000:ℚ) (13838253865220,13845138719379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36531840585360,36757921181921), powerIntervalFromScaled (63746361263/34263296000:ℚ) (36831138964435,37060511733050)⟩,⟨powerIntervalFromScaled (1641297173038711147/1000000000000000000:ℚ) (20757339407716,20780563831416), powerIntervalFromScaled (427863693384837579/250000000000000000:ℚ) (22078275867627,22105066253539)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (32474799084674,32657460365430), powerIntervalFromScaled (723232678453/411159552000:ℚ) (32738748928581,32924163971310)⟩,⟨powerIntervalFromScaled (609613290501173073/500000000000000000:ℚ) (13393149814167,13399142456776), powerIntervalFromScaled (640776550002179091/500000000000000000:ℚ) (14414401278686,14422473543710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817)⟩,⟨powerIntervalFromScaled (597451139742873073/500000000000000000:ℚ) (13001181201970,13006406913671), powerIntervalFromScaled (629315088677529091/500000000000000000:ℚ) (14035995830618,14043284148468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (36831138964435,37060511733050), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37131716787349,37364407585990)⟩,⟨powerIntervalFromScaled (827430284489223073/500000000000000000:ℚ) (21010665100667,21034563638228), powerIntervalFromScaled (862788730736179091/500000000000000000:ℚ) (22347331569467,22374863408881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (32738748928581,32924163971310), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33003818194278,33192008982484)⟩,⟨powerIntervalFromScaled (1229097822850009759/1000000000000000000:ℚ) (13553282236881,13559593290065), powerIntervalFromScaled (10093058914278239/7812500000000000:ℚ) (14586454253446,14594888027837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452)⟩,⟨powerIntervalFromScaled (1206411644935309759/1000000000000000000:ℚ) (13186179702809,13191765158761), powerIntervalFromScaled (9927018718940739/7812500000000000:ℚ) (14234150855544,14241847767670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37131716787349,37364407585990), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37433574549398,37669609296584)⟩,⟨powerIntervalFromScaled (1668394608726809759/1000000000000000000:ℚ) (21264425249663,21289003758531), powerIntervalFromScaled (106181126247413/61035156250000:ℚ) (22616885330175,22645164983210)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33003818194278,33192008982484), powerIntervalFromScaled (728797713571/411159552000:ℚ) (33270007311701,33460995881180)⟩,⟨powerIntervalFromScaled (1238923570049272657/1000000000000000000:ℚ) (13713283107175,13719915208545), powerIntervalFromScaled (1302224855086253687/1000000000000000000:ℚ) (14758408445880,14767206633421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940)⟩,⟨powerIntervalFromScaled (1217890760215572657/1000000000000000000:ℚ) (13371527028465,13377476900210), powerIntervalFromScaled (1282657037662253687/1000000000000000000:ℚ) (14432706336822,14440816914411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37433574549398,37669609296584), powerIntervalFromScaled (128975936211/68526592000:ℚ) (37736712744154,37976117418770)⟩,⟨powerIntervalFromScaled (1681899205561272657/1000000000000000000:ℚ) (21518607647478,21543871920009), powerIntervalFromScaled (1753737008845253687/1000000000000000000:ℚ) (22886924504094,22915958263537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (33270007311701,33460995881180), powerIntervalFromScaled (73158023113/41115955200:ℚ) (33537316709305,33731125147981)⟩,⟨powerIntervalFromScaled (624351865197152063/500000000000000000:ℚ) (13873139998745,13880095719776), powerIntervalFromScaled (328123234608618337/250000000000000000:ℚ) (14930250899738,14939416334891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107)⟩,⟨powerIntervalFromScaled (614669771185402063/500000000000000000:ℚ) (13557211109328,13563530011385), powerIntervalFromScaled (323656502211768337/250000000000000000:ℚ) (14631649804711,14640179059734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (37736712744154,37976117418770), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38041131863487,38283932504590)⟩,⟨powerIntervalFromScaled (847687136819802063/500000000000000000:ℚ) (21773200198155,21799155961834), powerIntervalFromScaled (441943418523843337/250000000000000000:ℚ) (23157436557137,23187230648649)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (33537316709305,33731125147981), powerIntervalFromScaled (734362748689/411159552000:ℚ) (33805746814076,34002397261841)⟩,⟨powerIntervalFromScaled (629219106283760281/500000000000000000:ℚ) (14032840616042,14040122462418), powerIntervalFromScaled (1322715688323626159/1000000000000000000:ℚ) (15101968789776,15111504238015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107), powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662)⟩,⟨powerIntervalFromScaled (620378954644660281/500000000000000000:ℚ) (13743220006949,13749912497007), powerIntervalFromScaled (1306565217105726159/1000000000000000000:ℚ) (14830968920024,14839921805422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38041131863487,38283932504590), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38346832397570,38593055104208)⟩,⟨powerIntervalFromScaled (854409863992860281/500000000000000000:ℚ) (22028190915021,22054843832680), powerIntervalFromScaled (1781781472560326159/1000000000000000000:ℚ) (23428409064794,23458969647112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (33805746814076,34002397261841), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34075298051541,34274812700096)⟩,⟨powerIntervalFromScaled (1268126926123644583/1000000000000000000:ℚ) (14192372792001,14199983203951), powerIntervalFromScaled (1332893002985276367/1000000000000000000:ℚ) (15273549419524,15283457577666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662), powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210)⟩,⟨powerIntervalFromScaled (1252145779687544583/1000000000000000000:ℚ) (13929541911192,13936612490310), powerIntervalFromScaled (1318474570896676367/1000000000000000000:ℚ) (15030651471371,15040032881242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38346832397570,38593055104208), powerIntervalFromScaled (16307393737/8565824000:ℚ) (38653814834896,38903485765920)⟩,⟨powerIntervalFromScaled (1722235484473044583/1000000000000000000:ℚ) (22283567918700,22310923588734), powerIntervalFromScaled (1795760309567676367/1000000000000000000:ℚ) (23699829710190,23731162875334)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34075298051541,34274812700096), powerIntervalFromScaled (739927783807/411159552000:ℚ) (34345970845778,34548371938475)⟩,⟨powerIntervalFromScaled (1277769781474917369/1000000000000000000:ℚ) (14351724485841,14359665838489), powerIntervalFromScaled (134302478161335469/100000000000000000:ℚ) (15444980219109,15455263715651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276)⟩,⟨powerIntervalFromScaled (1263503073096017369/1000000000000000000:ℚ) (14116165137519,14123618250323), powerIntervalFromScaled (133035397959345469/100000000000000000:ℚ) (15230685372482,15240500142269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (38653814834896,38903485765920), powerIntervalFromScaled (392860663373/205579776000:ℚ) (38962079662287,39215225036168)⟩,⟨powerIntervalFromScaled (1735621459810417369/1000000000000000000:ℚ) (22539319435224,22567383391810), powerIntervalFromScaled (180971009138265469/100000000000000000:ℚ) (23971686282196,24003798055670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (34345970845778,34548371938475), powerIntervalFromScaled (371355150683/205579776000:ℚ) (34617765619427,34823075451111)⟩,⟨powerIntervalFromScaled (643683344937929963/500000000000000000:ℚ) (14510883780936,14519158384641), powerIntervalFromScaled (67655546217400233/50000000000000000:ℚ) (15616248743164,15626910138611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276), powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312)⟩,⟨powerIntervalFromScaled (637414854922379963/500000000000000000:ℚ) (14303078124343,14310918159227), powerIntervalFromScaled (67110167673405233/50000000000000000:ℚ) (15431058659626,15441311566303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (38962079662287,39215225036168), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39271627364909,39528273459556)⟩,⟨powerIntervalFromScaled (874488785763379963/500000000000000000:ℚ) (22795433794172,22824211507487), powerIntervalFromScaled (91181536259625233/50000000000000000:ℚ) (24243966673607,24276863014604)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (34617765619427,34823075451111), powerIntervalFromScaled (29819712757/16446382080:ℚ) (34890682793700,35098923710551)⟩,⟨powerIntervalFromScaled (1296917563409374809/1000000000000000000:ℚ) (14669838882756,14678448983454), powerIntervalFromScaled (136315133225887789/100000000000000000:ℚ) (15787342668783,15798384455987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312), powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719)⟩,⟨powerIntervalFromScaled (1286125611049174809/1000000000000000000:ℚ) (14490269430480,14498500719804), powerIntervalFromScaled (135402260367567789/100000000000000000:ℚ) (15631759489109,15642455251374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39271627364909,39528273459556), powerIntervalFromScaled (131942363581/68526592000:ℚ) (39582458426280,39842631578860)⟩,⟨powerIntervalFromScaled (1762303737957574809/1000000000000000000:ℚ) (23051899426889,23081396303324), powerIntervalFromScaled (183752211908977789/100000000000000000:ℚ) (24516658879353,24550345680960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (34890682793700,35098923710551), powerIntervalFromScaled (187068834121/102789888000:ℚ) (35164722788391,35375917187773)⟩,⟨powerIntervalFromScaled (1306422314972071231/1000000000000000000:ℚ) (14828578116853,14837525896401), powerIntervalFromScaled (6865729536651849/5000000000000000:ℚ) (15958249793565,15969674398056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860)⟩,⟨powerIntervalFromScaled (1297390698596271231/1000000000000000000:ℚ) (14677727732676,14686354552968), powerIntervalFromScaled (6829058211195349/5000000000000000:ℚ) (15832776134872,15843919413333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (39582458426280,39842631578860), powerIntervalFromScaled (99327576107/51394944000:ℚ) (39894573328286,40158299935041)⟩,⟨powerIntervalFromScaled (1775599878230071231/1000000000000000000:ℚ) (23308704864715,23338926247096), powerIntervalFromScaled (9256920910285849/5000000000000000:ℚ) (24789750994775,24824234084177)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (35164722788391,35375917187773), powerIntervalFromScaled (751057854043/411159552000:ℚ) (35439886021886,35654056352190)⟩,⟨powerIntervalFromScaled (1315880858261281707/1000000000000000000:ℚ) (14987089926937,14996377503457), powerIntervalFromScaled (1383094552444878729/1000000000000000000:ℚ) (16128958033672,16140767813993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074)⟩,⟨powerIntervalFromScaled (1308624895131781707/1000000000000000000:ℚ) (14865441823240,14874468395394), powerIntervalFromScaled (1377570382033278729/1000000000000000000:ℚ) (16034096986136,16045692383503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (39894573328286,40158299935041), powerIntervalFromScaled (398793518113/205579776000:ℚ) (40207972551190,40475279067262)⟩,⟨powerIntervalFromScaled (1788865912250781707/1000000000000000000:ℚ) (23565838737315,23596789905115), powerIntervalFromScaled (1865216823952078729/1000000000000000000:ℚ) (25063231213943,25098516352624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (35439886021886,35654056352190), powerIntervalFromScaled (376920185801/205579776000:ℚ) (35716172911173,35933341671664)⟩,⟨powerIntervalFromScaled (41415409617529719/31250000000000000:ℚ) (15145362872974,15154992301196), powerIntervalFromScaled (696498585684152753/500000000000000000:ℚ) (16299455421984,16311652670025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696)⟩,⟨powerIntervalFromScaled (10311157219114461/7812500000000000:ℚ) (15053400607719,15062831097197), powerIntervalFromScaled (694649368385752753/500000000000000000:ℚ) (16235710545156,16247762606431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (40207972551190,40475279067262), powerIntervalFromScaled (66712788633/34263296000:ℚ) (40522656573644,40793569512894)⟩,⟨powerIntervalFromScaled (56315680021604719/31250000000000000:ℚ) (23823289771003,23854975940562), powerIntervalFromScaled (939509977745652753/500000000000000000:ℚ) (25337087828007,25373180711958)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (35716172911173,35933341671664), powerIntervalFromScaled (756622889161/411159552000:ℚ) (35993583871852,36213773612519)⟩,⟨powerIntervalFromScaled (26693179574584333/20000000000000000:ℚ) (15303385629376,15313358900980), powerIntervalFromScaled (280570733747225927/200000000000000000:ℚ) (16469730106303,16482317047637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696), powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066)⟩,⟨powerIntervalFromScaled (26620006189298333/20000000000000000:ℚ) (15241593102682,15251431619717), powerIntervalFromScaled (280199324198165927/200000000000000000:ℚ) (16437605425033,16450118637700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (40522656573644,40793569512894), powerIntervalFromScaled (401759945483/205579776000:ℚ) (40838625872700,41113171807534)⟩,⟨powerIntervalFromScaled (36306146899526333/20000000000000000:ℚ) (24081046787157,24113473111894), powerIntervalFromScaled (378558697647525927/200000000000000000:ℚ) (25611309223630,25648215483550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (35993583871852,36213773612519), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (671989193592487231/500000000000000000:ℚ) (15461146983210,15471466027172), powerIntervalFromScaled (353165987509383063/250000000000000000:ℚ) (16639770347575,16652749141793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (671070688115287231/500000000000000000:ℚ) (15430008433545,15440259033341), powerIntervalFromScaled (353165987509383063/250000000000000000:ℚ) (16639770347575,16652749141793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (40838625872700,41113171807534), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41155880923823,41434086485016)⟩,⟨powerIntervalFromScaled (914241293634887231/500000000000000000:ℚ) (24339098700636,24372270271267), powerIntervalFromScaled (476634333646083063/250000000000000000:ℚ) (25885883881412,25923609082914)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T1Pack4Fast.wy smallRowParametersB0T1Pack4Fast.wz smallRowParametersB0T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4816969273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4214633273129/8000000000000:ℚ)):ℝ)*|v|^p+(((53983/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5325031273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4367303273129/8000000000000:ℚ)):ℝ)*|v|^p+(((181033/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB0T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB0T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
